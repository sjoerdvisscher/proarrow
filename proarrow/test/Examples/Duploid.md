# What should a free duploid remember?

> The SMC design notes below record intermediate experiments. The current
> [SMC guide](../../SMC.md) uses one `Expr` representation. The old `WireP`
> cases are now positive `Expr @(Plain Pole)` terms, `TermP p` actions and
> `Expr @p` terms at an embedded `G` result.
> The formula kind `SYN p s` determines the interpretation of `Expr d g a`.
> Here `p :: Model c v` fixes both promonads and their object kinds.
> The earlier examples below use the notation of their respective experiments.
> Dialogue examples now use `runExpr @(Plain Pole)` and explicit computation binds.

For the experiment that interprets both cuts over the current SMC
representation, see [Direct-style terms and CBPV](Duploid/Direct.md).

Start from a directed graph with positive and negative vertices. Give each
edge a source and target, with no equations on edges. In Proarrow terms
this is a polarised quiver. The distinction between a pre-duploid and a
duploid matters even for this small signature.

This note uses definitions 1, 2, 7 and 9 of Guillaume Munch-Maccagnoni's
[Models of a Non-Associative Composition](https://guillaume.munch-maccagnoni.fr/files/duploids.pdf).
[Duploid.hs](Duploid.hs) contains the executable experiments.
The pre-duploid normal form argument below uses those axioms.

For the separate structural fragment with object generators alone,
start with [dialogue games](#the-free-dialogue-category-on-objects),
[focused terms](#a-direct-dialogue-instance-for-focused-terms) or the
[proof that both decide the same equations](#correctness-of-the-focused-normal-form).
The [translation of polarised edges](#from-polarised-edges-to-one-sided-commands)
connects the two fragments.
For finite coproducts, see [Additives at the command boundary](Duploid/Additives.md).
For the effect of identifying the two multiplicative units, see
[Multiplicative IsoMix](#multiplicative-isomix).

For the two sides of the normalizer, see [Polarised normal forms](#polarised-normal-forms).

## Structural normal forms and FREE

[Norm.hs](Duploid/Norm.hs) is the common interface experiment. It
keeps the original FREE object at each endpoint and interprets the
arrow in one of two typed categories.

    type Syntax cs = FREE cs (InitialProfunctor :: CAT Symbol)
    type data NORM cs = N (Syntax cs)

| Signature | Normal arrows | Extra structure |
| --- | --- | --- |
| `Plain` | [Dialogue rows](Duploid/Rows.hs) | |
| `Mix` | [IsoMix rows](Duploid/TypedMix.hs) | D I ≅ I |
| `Sums` | Dialogue rows | finite coproducts and distributivity |
| `MixSums` | IsoMix rows | both |

These are four particular structure lists, all including symmetric
monoidal Dialogue. The two additive signatures also derive a
terminal object D 0. The order of the classes in a signature matters
to the Haskell type. The aliases choose that order. The scope is
object generators labelled by symbols, with no generating arrows.

### Using the wrapper

For example, the following equality holds in the free Dialogue
category. A polymorphic categorical program can be instantiated
directly at the wrapper.

    type A = N (EMB "a") :: NORM Plain

    section :: Bool
    section = tripleNeg @A . doubleNegInv @_ @(Dual A) == id

For an existing FREE program, let `a` and `b` range over `Syntax cs`
and `x` and `y` over `NORM cs`.

    normalize   :: Theory cs => Free a b -> Norm (Into cs a) (Into cs b)
    denormalize :: Norm x y -> Free (UN N x) (UN N y)
    equivalent  :: Theory cs => Free a b -> Free a b -> Bool

`normalize` uses `retract`, the generator-free specialization of
`fold`, with `NORM cs` as its target. The corresponding object fold
`Into cs a` reduces to `N a` for concrete formulae. For an abstract
`a`, GHC needs `Ob (N a)` to identify those two types. For example,
to keep the original indices visible through both folds one can write

    rebuild :: (Theory cs, Ob (N a), Ob (N b)) => Free (a :: Syntax cs) b -> Free a b
    rebuild f = denormalize (normalize f)

Composition, tensor, currying and copairing combine the underlying
arrows directly. For equality alone, `equivalent` folds straight
into the row category, skipping the wrapper. IsoMix equality uses
[ordinary factoring and the reduced search](Duploid/AdditiveIsoMix.md#searching-only-at-empty-boxes).

### Reading a representative back

The desired round trip is `normalize (denormalize f) == f`. In the
other direction readback can change the expression while preserving
every lawful interpretation. For example, the inverse left unitor
followed by the left unitor on an atom reads back as Nil. Readback
does not promise shortest syntax or identical syntax for equal arrows.

Each `Norm` arrow carries the evidence relating its endpoint indices
to their internal row indices and back. The private `Object` class
supplies this evidence as part of the ordinary `Ob` constraint.
Pattern matching on the arrow recovers both shapes, so readback
needs no constraints from the caller. Only the witnesses for sums
and zero require distributivity, so a multiplicative arrow returns
to its original signature.

The algorithm routes a partition by symmetry and unitors, then
rebuilds values by tensor, injections and currying. It glues the
entries of a consumer with the captured block as a spectator.
At an exposed sum it distributes the spectator and copairs.
At zero it uses absorption followed by the initial arrow. A shape
with no exposed choices is already its own row. One call becomes
evaluation. In IsoMix, each pending call is converted to the tensor
unit and combined with the rest of the result. All of this runs on
the typed representatives, without recovering types from the
equality search.

### Changing theories

`interpret @ds` reads back and folds into `NORM ds` when the target
supports all source operations. For example,

    s = swap @(NORM Plain) @(Dual Unit) @(Dual Unit)

is distinct from identity in Plain. Its image under `interpret @Mix`
equals identity. The tests also compare the two paths from Plain to
MixSums on this example, check round trips in all four signatures,
and compare original and reconstructed arrows in finite relations.

## The free pre-duploid

Write a path in execution order, so `f ;P g` means `g • f` and
`f ;N g` means `g ◦ f`. The subscript is the polarity of the shared vertex.
For three arrows, the only association rule we need is

```text
(a ;p b) ;q c   →   a ;p (b ;q c)     when p ≤ q, with N < P
```

The order is a convenient encoding of the three allowed cases NN, NP and
PP. PN is absent. A path with internal vertices P and N can therefore have
two meanings even after the polarity of every vertex has been fixed.

Take terms to be typed binary trees of composable edges. Delete identities
on either side, retaining the empty path at each vertex. This deletion
respects every allowed rotation. If one of the three operands disappears,
both sides contract to the same term. For nonempty terms the rule above
gives a unique normal form.

* **Termination.** Sum the leaf counts of the left subtrees over all cuts.
  A rotation decreases this sum by the leaf count of `a`.
* **Local confluence.** Disjoint rotations commute, as do rotations inside
  the operands of another rotation. The only overlap is
  `((a ;p b) ;q c) ;r d` with `p ≤ q ≤ r`. Both orders reach
  `a ;p (b ;q (c ;r d))`. The necessary third rotation is allowed because
  `p ≤ r`.
* **Canonicity.** Termination and local confluence imply confluence.
  Two terms have the same normal form exactly when the pre-duploid axioms
  equate them.

The resulting trees have a simple invariant. A positive cut has a leaf
on the left. A negative cut can have a leaf or a positive cut on the left.
Composition joins two normal trees and pushes the join down the right
spine as far as the rule permits. In the example code each leaf stands
for the edge at that position in a fixed word. An implementation must
also retain the typed generator labels.

This gives the universal property. Every polarity-preserving interpretation
of the graph in a pre-duploid extends by evaluating the trees. The target
validates each rotation and identity deletion, so evaluation respects
normalization. It is the unique extension preserving identities and cuts
because those operations generate every term.

## A difference observable in Proarrow

Use `Costar ((,) Bool)` and the adjunction between pairing with a bit and
reading a bit. Let `V = P ()` and `C = N Bool`. Consider

```text
V  --flipBit-->  V  --readBit-->  C  --atFalse-->  C
```

A positive cut passes along the updated bit. A negative cut supplies a
function of the bit to the consumer. The consumer calls it at False.

| Expression | Function given to the consumer | Result |
| --- | --- | --- |
| `(atFalse ◦ readBit) • flipBit` | identity | False |
| `atFalse ◦ (readBit • flipBit)` | Boolean negation | True |

The results differ for either starting bit. No divergence or unsafe
operation is involved. Both terms also have exactly the same polarities.
The missing information in an ordinary path is the scope of the cuts.
A fold through ordinary free-category composition would erase it.

## Adding shifts

For a first universal property, require interpretations to preserve
chosen shifts strictly. Generate objects mutually by

```text
P ::= positive atom | Dn N
N ::= negative atom | Up P
```

Add the four typed arrows and equations below to the pre-duploid term
algebra. Here `p` is positive and `n` negative. The names are those of
[Proarrow.Category.Instance.Duploid](../../src/Proarrow/Category/Instance/Duploid.hs).

| Map | Type | Paper |
| --- | --- | --- |
| `up` | p → Up p | delay |
| `unup` | Up p → p | force |
| `down` | n → Dn n | wrap |
| `undown` | Dn n → n | unwrap |

```haskell
unup ◦ (up • f)       = f    -- f ends at p
(g ◦ undown) • down  = g    -- g starts at n
up • unup             = id   -- on Up p
down ◦ undown         = id   -- on Dn n
```

The quotient by the congruence generated by these equations and the
pre-duploid laws is the free duploid **with strict shift preservation**.
Interpret shifted objects recursively and send each structural arrow to
its chosen counterpart. This extends the preceding fold argument.
Section 3.5 of the paper uses a weaker notion of duploid functor, so
the strict universal property does not settle freeness for those functors.

The first two equations explain why adding adjacent inverse cancellation
to the pre-duploid normalizer is insufficient. In the second equation
the execution order is `down ;P (undown ;N g)`. It is already right
associated, and the inverse pair is separated. In fact `down` is
thunkable and `unup` is linear. Either a thunkable first arrow or a linear
last arrow permits the otherwise missing PN rotation. This is a property
of arrows, beyond the polarity of the intervening objects.

There is also a concrete overlap to resolve. In execution order,
`(up ;N unup) ;P h` can cancel to `h`, or rotate to
`up ;N (unup ;P h)`. The latter is stuck under adjacent cancellation
and right rotation alone. The same issue arises for ordinary free
categories with isomorphisms, but here only some ways of exposing an
inverse are legal.

## The command adjunction

[Adjunction.hs](Duploid/Adjunction.hs) implements the two categories and
their joint profunctor. The experiment uses the existing duploid of an
adjunction unchanged. Its input is a signature of operations between a
positive and a negative object. Give each original edge x → y its own
operation of type H(Pos x, Neg y). Remember which original edge it was,
since two different edges may have the same translated endpoints.

Write F for Return and G for Thunk. On objects these freely generate
negative types F p and positive types G n. The three families of normal
forms are mutually recursive.

| Syntax | Type | Meaning |
| --- | --- | --- |
| VId | V(p,p) | value identity |
| Box c | V(p,G n) | transpose of c in H(p,n) |
| KId | K(n,n) | context identity |
| Stack c | K(F p,n) | other transpose of c in H(p,n) |
| AtValue v | H(p,F q) | v in V(p,q) followed by the universal command at q |
| AtContext k | H(G m,n) | universal command at m followed by k in K(m,n) |
| Call v f k | H(p,n) | v in V(p,x), generator f in H(x,y), k in K(y,n) |

Two exclusions make transposition bijective. Boxing `AtContext KId` returns
VId, and stacking `AtValue VId` returns KId. The constructors are private.
In particular an identity at G n or F p has only one representation.

### Where the choice went

For shift-free generators a command is an ordered binary tree with the
generators at its nodes. An absent child means identity. To compose at a
positive object, attach the second tree at the rightmost vacant child of
the first. At a negative object, attach the first tree at the leftmost
vacant child of the second. These are precisely the two actions computed
by the instances in the experiment. Read a node back by placing its left
child before it at a negative cut and its right child after it at a
positive cut. The NP equation makes the order of these two attachments
immaterial.

The Boolean example has two different trees. The root is the generator
that remains when its input and output actions are exposed.

```text
(atFalse ◦ readBit) • flipBit     atFalse ◦ (readBit • flipBit)

    flipBit                               atFalse
         \                                /
        atFalse                       flipBit
         /                                 \
     readBit                              readBit
```

Only the second tree puts flipBit in the computation supplied to atFalse.
In both trees the inorder traversal is flipBit, readBit, atFalse.

### Why these operations should satisfy the adjunction laws

Here is a proof sketch for finite syntax. Write L(v,c) for lmap and
R(k,c) for rmap. Box and Stack below mean the smart transposes including
the two identity cases. The key substitution equations are

```text
L(Box c, AtContext k) = R(k,c)
R(Stack c, AtValue v) = L(v,c)
Box c . v             = Box (L(v,c))
k . Stack c           = Stack (R(k,c))
```

The exceptional identity cases follow directly from the definitions.
Count every constructor except VId and KId as one. Composition and the
two actions recurse on a strictly smaller sum of argument sizes. They
never increase the combined size, as seen by induction on the same
equations.

Prove associativity of V and K, both action laws and interchange together
by induction on the total input size.

* For V associativity a nonidentity last arrow is Box c. Expanding
  composition twice reduces the goal to the left action law on c. The K
  proof is dual.
* At a Call, the left and right action laws use associativity of smaller
  value and context arrows. Interchange acts on disjoint fields.
* At an AtValue, the left action law uses value associativity. For the
  right action law write the first nonidentity context as Stack c.
  The two sides reduce to R(k,L(v,c)) and L(v,R(k,c)). This is smaller
  interchange. For interchange itself, write the context as Stack c.
  The goal reduces to the left action law on c.
* At an AtContext, exchange left with right and Box with Stack.

Identity cases are immediate. The two transpose bijections are natural
by the last two substitution equations. This yields an adjunction in
the profunctor formulation used by Proarrow.

Given interpretations of the atoms and operations in another adjunction,
each constructor has a forced interpretation by identity, transposition,
universal command or profunctor action. The four substitution equations
hold there by naturality and interchange, so induction shows that this
fold preserves composition and both actions. This is the intended free
adjunction argument for strictly preserved chosen representations. The
executable fold currently specializes the target to an adjunction between
two copies of Hask and interprets atomic types as themselves.

## Universal property with chosen shifts

**Theorem.** Fix sets of positive and negative atoms. Form objects freely
by the two shifts and choose a set of named, typed edges between these
objects. Write Q for the raw terms above modulo the congruence generated
by the units, the three permitted associativities and the four shift
equations. Let A be the command adjunction with one operation per edge,
at its translated endpoints. Then the duploid D(A) is isomorphic to Q,
fixing objects and edges and strictly preserving both chosen shifts and
their four maps.

Consequently, any polarity-preserving assignment of atoms to a duploid
with chosen shifts and any interpretation of the edges at the resulting
types extends to **exactly one** strict duploid morphism out of D(A).
There is no bound on shift depth or on how cuts are nested.

This concerns finite mathematical syntax. In the prototype the atom
names are Haskell types. The theorem quantifies over assignments of
**all** the atoms in the signature, even those unused by edges. It uses
the typed constructors with the transpose identity exclusions above,
not the erased test observation `Shape`. The paper's weaker notion of
functor in section 3.5 does not require the same choices on the nose.

### 1. Compiling terms respects the quotient

Write δ, ε, ω, υ for delay, force, wrap and unwrap respectively. Use
`f ; g` for execution order, with parentheses significant. Put

```text
P(p) = p       N(p) = F p       for positive p
P(n) = G n     N(n) = n         for negative n
```

D(A)(x,y) is H(P(x),N(y)). Here H is the command family of A.
The positive identity and the maps δ and ω are represented at their
respective types by U = AtValue VId. The negative identity and the maps
ε and υ are represented by W = AtContext KId. The cuts in D(A) are

```text
c ;P d = R(Stack d, c)
c ;N d = L(Box c, d)
```

These formulas and the substitution equations give the duploid laws
directly. Cutting with U at a positive vertex is neutral because
Stack U is identity and R(Stack d,U) = d. The W equations are dual.
PP uses Stack(R(k,c)) = k . Stack c and the right action law. NN uses
Box(L(v,c)) = Box c . v and the left action law. NP is interchange.

If f has command c, then `f ;P δ` still has command c. Thus
`(f ;P δ) ;N ε` has command L(Box c,W) = c. Dually, if g has command d,
then `υ ;N g` has command d, and `ω ;P (υ ;N g)` has R(Stack d,U) = d. Finally
`ε ;P δ` gives W and `υ ;N ω` gives U. Thus compilation gives a
well-defined strict map C from Q to D(A), sending an edge e to
Call VId e KId. Keeping the original endpoints of e is essential.
For example, edges p → q and p → F q have the same command type.

### 2. Interpreting commands inside the quotient

Use the following argument in any duploid T, and in particular in Q.
Use positives and thunkable arrows for V, negatives and linear arrows
for K, and T(p,n) for H(p,n). For a value v and context k set

```text
L(v,c)  = v ; c                 R(k,c)   = c ; k
Box c   = c ; ω                 Stack c  = ε ; c
U       = δ                     W        = υ
```

These are well typed. Every command p → n is both thunkable and linear.
Wrap is thunkable and force linear by the shift laws. Both classes are
closed under composition (definitions 2 and 9 of the paper). The actions
are associative and commute since v is thunkable and k linear. These
properties mean precisely that the indicated outside arrow allows the
otherwise missing reassociation.

For clarity, the inverse of Box takes v to `v ; υ`. The two composites
reduce by NP and the inverse law for wrap in one direction, and by
thunkability of v and the other inverse law in the other direction.
Dually, the inverse of Stack takes k to `δ ; k`, using linearity of k.
In particular Box W and Stack U are identities. Naturality of Box
uses thunkability of v in `(v ; c) ; ω = v ; (c ; ω)`. Naturality
of Stack uses linearity of k in `ε ; (c ; k) = (ε ; c) ; k`.
This constructs the target adjunction and validates all four substitution
equations above. Thus interpreting normal commands preserves both
actions and both transposes. No assumption that every arrow of T is
thunkable or linear is needed.

### 3. Changing the endpoints

For each object x use four boundary maps. Each entry is an identity
when the endpoint already has the requested polarity.

| x | lₓ from P(x) to x | iₓ from x to P(x) | rₓ from x to N(x) | oₓ from N(x) to x |
|---|---|---|---|---|
| positive | id | id | δ | ε |
| negative | υ | ω | id | id |

For an arrow f from x to y and a command c from P(x) to N(y), define

```text
E(f) = (lₓ ; f) ; rᵧ
B(c) = (iₓ ; c) ; oᵧ
```

E and B are inverse bijections. In B(E(f)), reassociate using
thunkability of iₓ and linearity of oᵧ to cancel `iₓ ; lₓ` and
`rᵧ ; oᵧ`. In E(B(c)) use thunkability of lₓ and linearity of rᵧ
to cancel the opposite pairs. Each step moves an *outside* map that
permits reassociation.

E sends identities and shift maps to the U and W specified in step 1.
For example E(ε) = (υ ; ε) ; δ = υ by NP and the inverse law.
Likewise E(ω) = (υ ; ω) ; δ = δ. The other two maps already have
positive source and negative target.

**The cut calculation.** Let f go from x to y and g from y to z.
Write a = lₓ ; f and b = g ; r_z. Thunkability of lₓ and linearity of
r_z give E(f ; g) = a ; b with the original middle cut intact.

If y is positive, E(f) = a ; δ and E(g) = b. The positive cut gives

```text
R(Stack E(g), E(f))
  = (a ; δ) ; (ε ; b)
  = ((a ; δ) ; ε) ; b          by NP
  = a ; b                      by force after delay in context
```

If y is negative, E(f) = a and E(g) = υ ; b. The negative cut gives

```text
L(Box E(f), E(g))
  = (a ; ω) ; (υ ; b)
  = a ; (ω ; (υ ; b))          by NP
  = a ; b                      by wrap before unwrap in context
```

In particular we never slide an arbitrary arrow across a PN boundary.
These calculations apply equally when y is itself a shifted object.

### 4. The two inverse maps

Interpret each operation e in the adjunction of Q from step 2 by
E(e). Call the resulting interpretation of commands J. Define readback
on D(A) by S(c) = B(J(c)). This is exactly `reify` modulo Q's equations.
Step 2 shows J preserves actions and transposes. Step 3 shows that B
transports both cuts, identities and shifts. Therefore S is strict and
S(C(e)) = B(E(e)) = e. Induction on raw terms now gives S C = id on Q.

For the other direction it remains to show that **every normal command
is generated by duploid syntax**. This prevents extra, unreachable
arrows in D(A). Work in D(A) itself. The following evaluations are by
mutual induction on the normal forms.

* A value v read as a positive arrow compiles to AtValue v. The identity
  gives U. For Box c the recipe `c ;N ω` gives L(Box c,U) = AtValue (Box c).
* A context k read as a negative arrow compiles to AtContext k. The
  identity gives W. For Stack c, `ε ;P c` gives R(Stack c,W) = AtContext (Stack c).
* To produce the command AtValue v, follow the value by δ. To produce
  AtContext k, precede the context by υ. Both leave the representation
  unchanged. Encoding an edge with lₓ and rᵧ also leaves its command
  unchanged, since precomposing with υ uses Box W and postcomposing
  with δ uses Stack U.
* To produce Call v e k, precede the encoded generator by v and follow
  it by k. Indeed R(Stack c,AtValue v) = L(v,c), and
  L(Box c,AtContext k) = R(k,c). These are the substitution equations,
  including the identity cases. The result is the required Call.

Finally B at the outer endpoints leaves the command representation
unchanged. Precomposing with ω uses R(Stack c,U) = c and postcomposing
with ε uses L(Box c,W) = c. This proves C S = id on D(A).

The induction also explains why the apparent ambiguity in encoding an
edge causes no ambiguity in readback. The operation remembers the edge
itself and its original type. The requested outer endpoints determine
only the final pair of boundary maps.

The two inverse maps establish the theorem. Explicitly, the unique
extension to T is S followed by ordinary evaluation of raw terms in T.
Uniqueness follows from generation. As a corollary, two terms at the
same endpoints are equal in Q exactly when they compile to the same
typed command. This is a mathematical argument, not a machine-checked
proof or a generic decidable equality instance for arbitrary labels.

## Evidence and limits

For each length from one through seven, the test enumerates every
bracketing and assignment of polarities to the internal cuts. It checks
all four endpoint combinations. With one generator for each pair of
polarities this gives 40,268 cases. The comparison checks both directions
of equality and reads the command tree back to the original normal form.
For positive input and negative output it also compares direct and folded
Boolean interpretations at both initial bits.

A separate test generates raw syntax on six vertices, including both
single and double shifts, identities, the four shift maps, and five
generators. Two generators have the same translated endpoints. Checking
all bracketings up to five leaves gives 47,440 terms. Compiling, reading
back and compiling again preserves the observed command in every case.
This exercises C S on compiled inputs. The proof of S C uses equations in
the quotient and cannot be replaced by a syntactic comparison of raw trees.

Additional tests exercise both universal heads, the mixed actions, the
shift equations in generated contexts, nested shifts and inverse pairs
separated by reassociation. These are bounded checks. They do not decide
the universal property for weakly shift-preserving functors, or supply
a normalizer for dialogue structure, tensor or additives.

## What do linear μ and μ̃ add before the connectives?

In `Examples.Duploid.Binding`, read `Open s xs ys` as a command with
free inputs xs and free outputs ys. The two contexts are ordered. Each
position denotes a separate occurrence, even when two types coincide.

* μ binds an output of type A, leaving a producer focused on A.
* μ̃ binds an input of type A, leaving a consumer focused on A.
* A cut connects the two focused ports. Concatenate the remaining
  inputs in left-to-right order and do the same for the outputs.

`Pick` records the position and computes the context with that occurrence
removed. The syntax uses positions throughout, so no fresh names or
capture-avoiding renaming are needed. Reusing a Haskell expression gives
two copies with separate ports.

### The unary invariant

Start with identity wires, generators and shifts. Each has one input
and one output. If both subcommands have this shape, μ leaves the
left input and μ̃ leaves the right output. Their cut again has exactly
one of each. This proves the invariant by induction. A variable and
a covariable can be obtained by focusing opposite ends of an identity
wire. There is no choice of occurrence anywhere in this fragment.

Consequently, for f from X to A and g from A to Y, the command

    ⟨μ α. f(x, α) | μ̃ a. g(a, β)⟩

has free ports x and β. We interpret it by g • f at positive A and
g ◦ f at negative A. The type determines the operation at this cut.
The tree still determines which cut is inside the other. The bit
example above shows why erasing that distinction would lose information.
`bindTerm` exercises this interpretation on every internal node of the
bounded readback test. This is a semantics of linear binding by plugging
ports. It does not establish a general substitution theorem for System L.

### The first choice of occurrence

Introduce two opaque generators, with V positive and C negative.

    Send       V      ⊢ V, C
    Receive    C, V   ⊢ C

Connecting the second output of Send to the first input of Receive
leaves V, V ⊢ V, C. Connecting the first output to the second input
instead leaves V, C ⊢ C, C. These are different commands. Neither
generator comes with equations for a logical connective.

The adjunction has no interpretation of an arbitrary such generator.
`Residual` therefore records the selected positions, polarity and
subtrees. Only cuts between two compiled unary arrows reduce. In
particular, even an identity next to a primitive can remain explicit.

The existing SMC dialogue implementation can combine contexts using
monoidal structure and abstract with linear distributivity. Here we
can ask a smaller question first. Take a primitive with two outputs
and plug a unary consumer into each. Under what hypotheses do the
two orders of plugging agree, after matching the free ports? An
unconditional interchange law would be an extra assumption. Testing
that law in an effectful model is the next step before choosing
equations for these trees.

## Separating the two negations from the two shifts

[Mihejevs and Hedges, Canonical bidirectional typechecking, pp. 14–17](https://arxiv.org/pdf/2512.07511#page=14)
give four type constructors. Both pairs change polarity. A shift keeps
a term on the term side or a coterm on the coterm side. Negation exchanges
those sides. In particular, ¬ takes a positive expression to a negative
coexpression and ∼ goes the other way. The corresponding comatch and
match rules bind a variable in a command. The diagram relates judgements,
so reading every arrow as a functor on types loses information. Section
9.2 leaves operational semantics as future work. The typing rules alone
do not assert an equation identifying ∼¬A with A.

### A model from the existing Dialogue class

In `Examples.Duploid.Dialogue`, for a symmetric dialogue category K
write D for its tensorial negation, V = K and C = Kᵒᵖ. Write Bᵒᵖ for
the object on the other side. The command profunctor is

    H(A, Bᵒᵖ) = K(A, D B).

Its action on f : A' → A and g : B' → B sends h to D g ∘ h ∘ f.
The four operations in this particular model are

    ¬A     = Aᵒᵖ         ∼(Bᵒᵖ) = B
    ↑A     = (D A)ᵒᵖ     ↓(Bᵒᵖ) = D B.

The first line reverses arrows and cancels in both directions. The
second line preserves arrows and gives the adjunction ↑ ⊣ ↓.

To see the less immediate half of the adjunction, put

    J(A,B) : K(A,D B) ≅ K(I,D(A ⊗ B))

using the left unitor and linDist. Transpose by applying J, acting
by D on the symmetry, then undoing J with A and B exchanged. Doing
this twice cancels both copies of J against their inverses and swaps
twice. By naturality, transposing h : A → D B gives D h ∘ η_B,
where η_B is the transpose of the identity on D B. Expanding J
at that identity gives precisely doubleNegInvDefault in Dialogue.hs.
This proves the formula used by coindex and gives

    K(A,D B) ≅ K(B,D A) = C(↑A,Bᵒᵖ).

No inverse for η is needed. With par on C induced by tensor on K,
linDist itself moves a port across the boundary

    H(A ⊗ B, C'ᵒᵖ) ≅ H(A, ¬B ⅋ C'ᵒᵖ).

In particular, the object representing par on the opposite side is
not the derived single-category encoding D(D A ⊗ D B).

### What this buys us

In CPS Bool, a command on A and B is a function A → B → Bool.
Transposition exchanges its arguments. The test checks all 16 binary
Boolean functions on all inputs. At A = Bool, ∼¬A is Bool, whereas
↓↑A is (Bool → Bool) → Bool. Returning x applies the continuation
to x. The constant True computation differs from every return on the
constant False continuation. Even with strictly cancelling negations,
two commands that ignore their continuations and answer True and False
respectively can still win in different bracketings of the same mixed
cut. The test uses the existing Duploid composition for this example.

This constructs a model from Dialogue. An arbitrary free adjunction
does not supply an equivalence Vᵒᵖ ≃ C. Even the choice C = Vᵒᵖ
does not by itself supply linDist.

### Polarised syntax at the SMC boundary

[SMC syntax](../../src/Proarrow/Tools/SMC/Internal/Syntax.hs) now
separates the two sorts before interpretation. Given A of kind `POS k`,
both `Neg A` and `Up A` have kind `NEG k`. Given B of kind
`NEG k`, both `CoNeg B` and `Dn B` have kind `POS k`.
The kinds rule out `Up (Up A)`. Even `CoNeg (Neg A)`
remains a distinct syntax tree until interpretation.

Use `V a` for positive formulas and `C b` for negative ones.
The shifts use the object maps of the adjunction of `Pole`.
The Boolean tests in [Dialogue.hs](Duploid/Dialogue.hs) check cancellation
of both logical negations and exhibit extra computations under both
double shifts.

An `SMC.do` bind executes a term of type `Up A`. Binding a term of
type `Dn (Up A)` keeps it stored. Both interpret as D D A at the
term level. [Cbpv.hs](Cbpv.hs) tests the evaluation order.

Pass positive values directly. To store a negative computation at B,
use `thunk`. Its formula becomes `Dn B`.
Use `Receiver A` for a stored consumer and `CoNeg (Up A)` for the
covalue of a computation returning A. Both denote the tensorial dual
of A at the pole.

### One formula, several adjunctions

SMC uses
[one grammar](../../src/Proarrow/Tools/SMC/Internal/Syntax.hs).
`POS k` is `SYN (Plain (Pole @k)) P` and `NEG k` is `SYN (Plain (Pole @k)) N`.
`Interp` selects `V` or `C` according to the polarity of the formula.
Both categories stay fixed as a shift changes the
side. This avoids forming the opposite of the opposite. The side
index is essential even when v and c coincide, as in the state example.

[Cbpv.hs](Cbpv.hs) interprets the same positive formula
`Dn (Up (F a))` under different adjunctions. Its interpretation
`V adj (Dn (Up (F a)))` reduces to `adj % (adj %% a)`. The program
`\x -> thunkC (give x)` implements the unit of the adjunction.

| Adjunction | Positive object | Image of a value x under the unit |
| --- | --- | --- |
| Identity on Hask | `a` | `x` |
| Boolean state | `Bool -> (Bool, a)` | `\s -> (s, x)` |
| Free command adjunction | `Thunk (Return a)` | The formal unit at a |
| Dialogue pole | `Dual (Dual a)` | Double negation introduction |

Logical negation needs a way to turn an object around. In this experiment
`Neg` and `CoNeg` are available when c is `OPPOSITE v`. They wrap and
unwrap `OP`. In particular the Boolean state adjunction supplies both
shifts without supplying this negation.

The structural connectives have the same meaning on either side.
`I` and `:**` use the monoidal structure, `Zero` and `:||` use coproducts,
`Top` and `:&&` use products, and `:->` uses the internal hom.
`Bottom` and `:##` specialise `I` and `:**` to the negative side.

For the dialogue pole, a negative product is a coproduct in v and
a negative coproduct is a product in v. In particular,
`CoNeg (Neg a :|| Neg b)` and `a :&& b` have the same interpretation.
For Boolean state, negative products are ordinary pairs and negative
coproducts are ordinary sums. The syntax can name these connectives even if an interpretation
lacks the corresponding structure. The object equations alone do not
provide introduction rules, elimination rules or laws for cuts.

### Terms over an adjunction

The [SMC examples](../../src/Proarrow/Tools/SMC/Examples.hs) keep the
variable context Γ in v.
For `adj :: c +-> v`, a formula's side determines the judgement.

| Result | Denotation | Underlying SMC type |
| --- | --- | --- |
| Positive A | Γ → V A in v | `Wire d (Wires adj g) (F (V adj a))` |
| Negative B | adj Γ (C B) | `WireP adj d (Wires adj g) (F (C adj b))` |

[Internal.Term](../../src/Proarrow/Tools/SMC/Internal/Term.hs) uses one
newtype for ordinary wires and polarised terms. The closed type family
`Denote` determines the type of the stored arrow.

    newtype TermAt sem d g a = MkTerm (Denote sem g a)

    type WireTerm p = TermAt (Direct p)
    type WireP p d g a = WireTerm p d g (WireForm a)
    type CBPV adj = TermAt adj

The shared `BuildTerm` class takes the same interpretation, `Direct p` or
`adj`. This lets the tuple binder select the conversion from its
first non-unit component and leave the tensor and unit to that interpretation.

`Env g` interprets the tensor of the variables in g.
At P, `Arrow` selects the hom of v and `Result` selects V. At N they
select adj and C. When two terms have the same arrow type, `reindexTerm`
can change the indices while keeping the arrow. This implements `recast` and
`value`. A wire bind with a polarised continuation uses the same operation
internally to expose the body as a wire and restore its result formula.
The wire index lets GHC distinguish a tensor from an embedded object
with the same interpretation.

### What determines a context?

    type Context p = [(Nat, SYN p P)]
    type Ctx k = Context (Plain (Pole @k))
    type Term d g (a :: POS k) = Expr d g a
    type TermP p d g a = Expr @(ViaForget p) d g (Up a)

The formula at a bound variable stays in its context. For example, the
context containing a suspended bit at slot zero is

    type Input = '[ '(0, Dn (Up (F Bool)))]

The categories alone do not determine the object of inputs. Both
identity and Boolean state use Hask for v and c. With identity the
input is a Bool. With state it is a function Bool → (Bool, Bool).
[Contexts.hs](Duploid/Contexts.hs) checks both equalities at compile
time. It also checks that `CoNeg (Neg (F a))` denotes a at the pole.

The formulas in a context determine the interpretation. `Env g` tensors
their interpretations together. `Merge g h` splits the interpreted union
into two inputs, copying the value of a shared variable. `Thin` and
`BindVar` use the same interpretation for discarding and binding.

`toSMC` checks the result formula directly. In `proc`, an action of type
`TermP p d g a` returns a value at `a` in the Kleisli interpretation.
`procId` selects `Id` for this promonad, as in the `throughFeedback` example.
The two interpretations give different meanings to `Up`. At the dialogue
pole a computation receives a continuation, while in `ViaForget Id` it
returns an ordinary value.

[The state experiment](Cbpv.hs) runs the same `stateTrace` under
`BitState` and `KleisliForget (Induced BitState)`. The first uses
`F a = (Bool, a)` and `U b = Bool -> b`. In either interpretation a
computation returning a value has the behaviour of a state transition.
The program suspends a read, flips the bit, forces the read and returns
the input, the old bit twice and the new bit. For every input and initial
state the read observes the updated bit and the flip runs once.

Pairing two flips directly under `BitState` supplies both with the same
input state. Under `KleisliForget (Induced BitState)`, pairing threads
state through the two flips using strength. This works even though
`Induced BitState` has no `MonoidalProfunctor` instance.
For `KleisliForget (State Bool)`, pairing a flip on the left with a read
on the right likewise agrees with flipping first.
Reversing the binds while keeping the result positions fixed changes
the bit observed by the read.

The public `proc` compiles the body with `cbpv @(KleisliForget p)`
and unwraps the resulting arrow. A pure result enters through `give`.
[Contexts.hs](Duploid/Contexts.hs) compares wire application with
`(-<)` applying promonad arrows through `KleisliForget p`.
Both examples use the same `proc`. A suspended input can also be
forced directly or passed to a wire as its underlying reader function.

    native = S.proc @Bit @(Bit :** Bit) \x -> S.do
      y <- readBit -< ()
      z <- Reader snd -< x
      (y, z)

The example tests both this route and a mixed block against the ordinary
Reader program. The Writer example uses explicit binds to determine the
order of effects before constructing a tuple.

    nativeOrder = S.proc @Bit @(F Inputs) \x -> S.do
      r <- right -< ()
      l <- tick "left" -< x
      finish -< ((l, x), ((), r))

The log is `["right", "left", "finish"]`. Swapping the two binds changes
the log without changing the order of the values passed to `finish`.
Pairing the two computations with `(**)` runs the left one first.

    program = S.proc @Bit @(Bit :** Bit) \x -> S.do
      (y, z) <- (tick "left" -< x) S.** (right -< ())
      w <- tick "after" -< y
      (z, w)

The log is `["left", "right", "after"]`. In either program binding a computation
once and using its result twice produces just one log entry.

In [Transform.hs](Duploid/Transform.hs), `swapped` stays in the
cross-category interpretation `SearchLog` throughout.

Ordinary `lift` accepts a positive term at its interpreted object.
For example, `invert` uses an ordinary SMC arrow on a bound bit
while retaining its context and binding depth.

    invert = S.do
      x <- flipBit
      S.value (S.liftWire @Bit @Bit not x)

Keeping a as an index lets GHC infer a formula before
interpreting it. For instance, under the identity adjunction, A and
↓↑A can have identical interpretations. Replacing the newtype with
a type family returning the corresponding SMC term loses that distinction
and makes even the first bind of `twice` ambiguous.

The families `V` and `C` compute the objects of v and c separately.
The side index of `SYN` determines which family to use even when the
outermost connective is unknown.

Write L for the left adjoint and R for the right adjoint.
`give` embeds a value A into ↑A using `corepUniv`.
`thunkC` and `forceC` are the two directions of representability
between adj Γ B and Γ → R B. For m in adj Γ (L A) and a continuation
k in adj A B, `coindex k` is a morphism L A → B in c. Binding is

    thenClosed m k = rmap (coindex k) m

The result B can be any negative formula. For instance, `alternatives`
ends in a product of two computations. It pairs the transposes of its
branches in c and transposes back. Under identity this agrees with
ordinary SMC's `with (inl x) (inr x)`. With Boolean state each alternative
carries the state after the first operation. With Op-Op the caller
supplies a left or right continuation to select the branch.

If k also uses variables Δ, its source is Δ ⊗ A. Both SMC binders
use the same sequencing operation.

    thenOpen :: adj Γ (L A) → adj (Δ ⊗ A) B → adj (Δ ⊗ Γ) B

It first carries Δ through the computation by strength, then uses
`thenClosed`. The strength acts on arrows as follows.

    adj Γ (L A) → adj (Δ ⊗ Γ) (L (Δ ⊗ A))

The key is that Δ acts **under L**. In the negative category this reads

    (L Γ → L A) → (L (Δ ⊗ Γ) → L (Δ ⊗ A))

Only arrows between free computations need this action. The promonad
[Induced](../../src/Proarrow/Profunctor/Instance/Induced.hs) stores
`adj Γ (L A)` directly. Its identity is `corepUniv` and its composition
is `thenClosed`. Eliminating the intermediate object of `AdjMonad adj`
by co-Yoneda gives the same representation.

Binding a polarised `Up` in `SMC.do` uses `Strong Tensor (Induced adj)`.
The strength must preserve identity and composition. We check these
laws alongside the strength laws in `Props.FinRel` for three models.

* `KleisliForget p` uses the strength of p, even without a right adjoint.
* `Pole` uses `linDistInv` to feed Δ to a continuation, transforms
  that continuation, and uses `linDist` to abstract Δ again.
* `PairingP p r` does the same by currying with answer object `p % r`.

When the right adjoint exists, the corresponding functorial strength
is Δ ⊗ R L A → R L (Δ ⊗ A). In Hask, the left strength maps the function
pairing the captured environment with a value over R L.

    twice choose = S.cbpv @adj @S.I \() -> S.do
      x <- choose
      y <- choose
      (x, y)

The first result is captured across the second operation. The bind at
`Up Bit` needs a negative continuation. SMC infers the tuple's positive
formula first and applies `give` to the whole tuple. A continuation
already returning a negative formula needs no shift. Giving True
twice returns (True, True). Reading and flipping a bit twice from False
returns (False, True) and restores False. A CPS operation invoking its
continuation on both booleans returns all four ordered pairs.

### Ordinary dialogue binds

In ordinary SMC a computation m and its body k are stored as wires.

    m :: Γ → Dual (Dual A)
    k :: Δ ⊗ A → Dual Y

At `Pole`, tabulating these wires gives exactly the two arguments of
`thenOpen`, with B = OP Y. Indexing the result and swapping its inputs
puts Γ before Δ again. The comparison with the direct dialogue formula
is

    bindPole m k = bindDual k . (m ** id)

[LinearLogic.hs](LinearLogic.hs) checks this equation on finite relations
and in CPS with a continuation that can be skipped or called twice.
The `Answer` instances identify the result wire. At the IsoMix unit
they use the isomorphism between I and Dual I on either side of the
bind. Both forms use the same `S.do` notation. A polarised value binds by
substitution, `Up a` sequences a computation, and an ordinary term
uses wire patterns. When a wire bind ends in a polarised term, it
binds against the underlying wire and retains the result formula.
The `mixed` example uses all three in one block under the identity
adjunction. The two interpretations share a pattern matcher. Ordinary
SMC can also run a computation nested in a tensor pattern.

### Indexed dialogue terms

[Dialogue.hs](Duploid/Dialogue.hs) checks the correspondence on open
terms. For any negative dialogue formula B the target of an ordinary
wire is definitionally the representing object of the pole.

    V (Dn B)         = Pole % C @(Plain Pole) B
    CBPV @Pole d g B ≅ CBPV @Pole d g (Dn B)

The first line holds by reduction. The second uses the representation
isomorphism. Both inputs are definitionally `V @Pole (Mul g)`, so
the conversions retain the original context without inspecting it.
For the inverse, tabulation needs object evidence for `C @Pole B`.

The forward conversion uses `thunk`, and `force` resumes the
computation. Both conversions concern the arrow at a specified formula. Its
interpretation alone cannot recover the syntax.

The test carries y past an effect on x and compares both binders
against `f x (\z -> k (z, y))`. It enumerates 256 Boolean CPS effects,
four input pairs and sixteen continuations. For external effects the
[composition with the pole](#effects-on-both-sides-of-the-pole) gives
the corresponding description of `WireP`.

### Patterns and polarity

A pattern has one job. Given the context H used by its body, it
introduces the variables and constructs the wiring

    Δ ⊗ V A → H

where Δ is what remains after removing the pattern variables from H.
A variable uses SMC's `BindVar`, the unit pattern uses the right
unitor, and a pair composes the two wirings using the associator.
Only leaves that bind a variable need a fresh id. Nested pairs work
directly and tuples through arity six associate to the left.

    swapChoices choose = S.do
      (x, y) <- S.operation @adj @(Up (Bit :** Bit)) (twice choose)
      ((), (z, w)) <- ((), (x, y))
      (w, z)

The first bind runs an `Up` computation. Its continuation can be
entered repeatedly, as in the search example. The second bind
substitutes a positive value into the body. It needs no strength.
In particular, a component of type `Dn b` remains a thunk until
`forceC` is used. A pure body can itself return a positive result.

Polarity selects these two rules before any matching takes place.
The choice of variable or tuple pattern still uses an incoherent
default for a single variable, as in ordinary SMC. The polarised
binder works on explicit `I` and `:**` formulas. Both interpretations
can match embedded units and tensors when the component objects can be
inferred.

### Ordinary actions as Kleisli computations

Ordinary `proc` uses the same computation binder as CBPV.

    type TermP p d g a = Monadic @(ViaForget p) d g a
    type ViaForget p = Values (KleisliForget p)

A command at this interpretation wraps a single arrow of `p`. When
the continuation needs a captured input `x`, `thenOpen` uses the
strength of `Induced (KleisliForget p)`. For an action `m :: p g a`,
this amounts to applying `act @Tensor @p @x m` to obtain
`p (x ** g) (x ** a)`. The binder then merges the captured inputs
with the inputs of the action. Feedback uses the same sequencing rule
after tracing the recursive variables.

[The state test](Cbpv.hs) exercises `proc` with `Induced BitState`,
which has strength but no tensor instance. [The writer tests](Duploid/Transform.hs)
check that even a statement such as `() <- u` runs in program order.
Pairing computations with `(**)` additionally requires `Freyd p`.

### A promonad in the negative category

[Transform.hs](Duploid/Transform.hs) starts with a corepresentable
`adj :: n +-> k` and a promonad `p :: CAT n`. Write L for `adj %%`.
The free functor into the Kleisli category maps b to `KL b`. Its
heteromorphisms are `KleisliForget p a (KL b)`, which contain a
single `p a b`. This is corepresentable because exactly those arrows
go from `KL a` to `KL b`. If p is representable, its representing
object also gives the right adjoint at `KL b`.

    type Effect adj p = adj :.: KleisliForget p
    type Transform adj p = AdjMonad (Effect adj p)

The composite has left object map A ↦ KL (L A). Thus

    Effect adj p Γ (KL B)     ≅ p (L Γ) B
    Transform adj p A B       ≅ p (L A) (L B)

The first isomorphism is `coindex` followed by unwrapping the Kleisli
arrow. The second follows by composing with the final Kleisli arrow
in `CorepStar`. Going back inserts the universal arrow. The inverse
equations use the coend identifications of profunctor composition.
Identity and composition on the right are those of p, so neither
a right adjoint nor a distributive law is required for sequencing.

* The Kleisli embedding uses `KleisliForget p`. At ↑A, `toCBPV`
  wraps the original action p Γ A. At the boundary, `proc`
  unwraps the action. An open bind uses `act` to carry Δ through the action.
  The two logged steps in the test use the non-representable promonad
  `HaskValue [String]` and agree with `SMC.proc`.
* For Boolean state, L A is (Bool, A). The transformed arrow agrees
  with `runStateT`. Taking p to be `Kleisli IO` gives a program from
  (Bool, A) to IO (Bool, B). The same `twice` program records both
  states in an IORef and returns the two observations in order.

This placement of effects matters. If adj also has right adjoint R
and p represents a monad M, the resulting monad is R M L. It need
not be a composition of M with R L. In particular, IO on Hask
does not directly supply a promonad on the opposite side of Op-Op.

The right adjoint is still needed for general thunking. Negative with
requires products in the new negative category, now the Kleisli
category of p. Neither operation follows from a bare promonad.
The open bind needs no monoidal structure on the transformed promonad.

`SMC.with` pairs values at the positive formula `a :&& b` and offers
a product of computations at the negative formula `a :&& b`.
For a corepresentable promonad, two arrows out of Γ transpose to
maps out of `p %% Γ`. Pairing those maps gives the Kleisli product
even when the tensor in the base category is not cartesian.

[LinearLogic.hs](LinearLogic.hs) interprets `ways` using both
`KleisliForget (Reader (OP F2))` and `Pole @FINREL`. The same negative
formula offers the original pair or its swap. The reader receives
an extra environment and the pole receives a choice of continuations.
Both interpretations agree with `bothWaysT` after accounting for
the reader's extra input.

### A promonad in the positive category

Dually, take `adj :: n +-> k` representable by R and a promonad
`p :: CAT k`. The same Kleisli category serves as the co-Kleisli
category when p is corepresentable. Its arrows from `KL a` to `KL b`
are p a b, or equivalently arrows from `p %% a` to b in k.
Hence `KleisliFree p` has right object map b ↦ KL b for any promonad,
and left object map KL a ↦ p %% a for a comonad.

    type Coeffect adj p = KleisliFree p :.: adj
    type CoTransform adj p = AdjComonad (Coeffect adj p)

    Coeffect adj p (KL A) B  ≅ p A (R B)
    CoTransform adj p A B    ≅ p (R A) (R B)

Both sides of the second isomorphism are promonads. With a full
adjunction L ⊣ R and a corepresentable p, the object comonad is L W R,
where W is the comonad of p. Its co-Kleisli composition corresponds
to composition in p. This uses a corepresentable promonad, distinct
from the `Procomonad` class.

Take L A = (Bool, A) and R B = Bool → B again. Putting a monad M on
the negative side gave Bool → M (Bool, A). Putting a comonad W on
the positive side gives (Bool, W (Bool → B)), the store transformer.
The test uses W X = (Int, X). Extraction looks up the current position.
Extension keeps the environment and the current position, and computes
a new lookup function by running the observer at each possible focus.

### Ports for explicit sequents

In [Sessions.hs](Sessions.hs), `C @Pole` interprets the seller's
formula `Neg Details :## Up Result`. Its two components are
`OP (V Details)` and `OP (Dual (V Result))`.

For the open cuts in the retired sequent prototype, let A denote a
positive atom interpreted by a. The two formulas give four ports.

| Formula | Input syntax | Output syntax |
| --- | --- | --- |
| Positive A | `F a` | `F (OP (Dual a))` |
| Negative ¬A | `F (Dual a)` | `F (OP a)` |

The rows use the existing duploid endpoint maps. Each row describes
the matching ends of one logical cut. The SMC expressions in a column
alone cannot recover polarity. For example, a negative input of
`Neg A` and a positive input of `Dn (Neg A)` both give `F (Dual a)`.
A cut selected by polarity must therefore retain the logical formula
until that choice has been made. The prototype made this choice explicitly.

### A broker with two ports

The [broker](Sessions.hs) connects a buyer to a seller. Write A for
the order formula and R for the receipt.

    A = Name ⊗ Credit ⊗ ↓(¬R)
    Ports = ↓(↑A) ⊗ ↓(¬A)

In SMC this gives `type Ports = Thunk Buy :** Receiver Buy`.
The buyer supplies a suspended computation of an order. The seller
supplies a stored consumer of orders. At the pole the two ports
therefore denote D D A and D A, as in the original par encoding.

    (name, credit, toBuyer) <- force fromBuyer

This bind runs the buyer's computation and splits the order. The broker
keeps the name and credit and builds a new return address. When the
seller sends the receipt, this address annotates it and forwards it to
the buyer's original address.

In `brokeredDeal` the buyer supplies `thunk (give (tea, card, reply))`.
Here the first port receives η applied to the order, so running it
simply hands the order to the broker. This uses the evaluation law for
η and does not assume D D A ≅ A.

The direct-style comparison `brokerDirect` takes the seller and reply
as parameters. It receives the receipt through a computation bind.
The tests compare its result at both `Pole` and `KleisliForget Id`
with the session above.

### Four focused judgements and two cuts

Here is a proposed interpretation of the structural core of
[figures 7–9 of Mihejevs and Hedges](https://arxiv.org/html/2512.07511v1#S7).
The paper specifies typing rules. The following choice of semantics
uses the symmetric dialogue model above. Work linearly, with equality
for subtyping. Write R = D I and suppress associators and symmetries.

**Free ports.** Interpret each input by `Pos` and each output by
`Neg` from the duploid construction. Strip the outer OP on outputs
when forming the argument of the uncurried pole.

| Logical port | Object in V passed to the command | Paper's block |
| --- | --- | --- |
| positive input A | A | Σ |
| negative input Bᵒᵖ | D B | X |
| positive output A | D A | X |
| negative output Bᵒᵖ | B | Σ |

Let G and H be the tensors of the input and output rows respectively.
A command is `Pole G (OP H)`, equivalently G ⊗ H → R. Write W = G ⊗ H.
Exchange can instead group W by X and Σ. Keep track of each port's
logical side and polarity even when two interpretations coincide.
In particular, apply D to each X port separately. No monoidal
comparison for D is assumed.

**Focus.** For a port contributing U, the body of a binder is
W ⊗ U → R. Currying gives W → D U. This yields all four rows.

| Judgement | Binder | Port removed | Arrow in V |
| --- | --- | --- | --- |
| positive term (expression) | μ⁺ | positive output A | W → D D A |
| positive coterm (pattern) | μ̃⁺ | positive input A | W → D A |
| negative term (copattern) | μ⁻ | negative output Bᵒᵖ | W → D B |
| negative coterm (coexpression) | μ̃⁻ | negative input Bᵒᵖ | W → D D B |

In the prototype, `abstractOutput` implemented either μ and
`abstractInput` either μ̃. The focused result after currying is
`Sequent (Pairing (Dual u)) d g h`. The two existing focused views
of `Pole` give the same four rows *before* currying. For example, a
positive term focuses an output of kind C with object OP (D A),
while its pattern focuses an input of kind V with object A.
The two foci match at logical A. Their physical ports are dual.

**Variables.** At positive A, the variable denotes η_A : A → D D A
and the covariable denotes id on D A. At negative Bᵒᵖ the variable
denotes id on D B and the covariable denotes η_B. Uncurrying gives
the evaluation wire in each case. Thus an ordinary SMC variable id
at A enters the positive expression judgement via η_A.

**Cuts.** In both cases `cutOpen` takes the checkable premise first.
After splitting the free ports, it evaluates at D A or D B.

    cut⁺ e p = ev_{D A} ∘ (e ⊗ p)      e a term,    p a coterm
    cut⁻ t k = ev_{D B} ∘ (k ⊗ t)      t a term,    k a coterm

In CPS these are e(p) and k(t), respectively. The opposite order of
the logical premises matters. The prototype tested both cuts with
free inputs and outputs on both sides. The negative case also bound
another port of the resulting command.

For the unary case let f be the term and g the coterm. At A the
pattern is the underlying V arrow of `coindex g`. Plugging it into
the output of f is `rmap (coindex g) f`, exactly (•). At Bᵒᵖ the
copattern is `index f`. Plugging it into the input of g is
`lmap (index f) g`, exactly (◦). These equalities follow by uncurrying.
Neither requires composing two arbitrary profunctor elements.

**Mixed rules.** Logical negation exchanges sides with the same
underlying object. The introduction and cointroduction rules preserve
the D D arrow, and match and comatch curry a Σ port to a D arrow.
For shifts, ↓Bᵒᵖ = D B and ↑A = (D A)ᵒᵖ. Thus down-introduction takes
W → D B to W → D D D B by η_{D B}. Up-cointroduction uses η_{D A}
dually. Their matching rules curry an X port to a D D arrow. No step
cancels double negation.

This checks the judgement shapes, binders and cuts. It does not fix a
sequencing policy for tensor introduction with two effectful expressions,
interpret arbitrary subtyping or prove a full operational semantics.

### System L on ordinary SMC terms

The [relay](Duploid/Dialogue.hs), [broker](Sessions.hs) and
[Jermaine](Duploid/Jermaine.hs) examples express the four judgements
directly in SMC. Each logical variable or covariable
is a Haskell binder. Both allocate from one depth counter. Thus the
one SMC context contains all the free ports, with distinct ids by
construction. This works when building a program from binders. It
does not give a procedure for merging independently numbered open
sequents.

All judgements use `CBPV`. The result formula determines the role.

| Judgement | Positive formula a | Negative formula b |
| --- | --- | --- |
| Value or covalue | `a` | `CoNeg b` |
| Term | `Up a` | `b` |
| Coterm | `Neg a` | `Up (CoNeg b)` |

`give` introduces a computation returning a value. A consumer has type
`Expr d g (Neg a)`. The binder `cont` abstracts its input.
Supply that input with `cut k x`. For a negative formula
`b`, `mu` binds a stack and `k <| m` connects it to a computation.
The relay captures the continuation inside a consumer, so it needs the
continuation as a value of formula `CoNeg b`. It binds this value with
`doubleNegC (cont body)` and supplies it with `cutN`. Both `cut` and
`cutN` yield a command at `Bottom`. The relay checks every Boolean
continuation.

Ordinary `(**)` and pair patterns handle tensors. For `a :## b`, the operator
`(##)` pairs the two covalues and a pair pattern separates them.
Pairing the underlying wires does not run either computation.
A caller can sequence computations explicitly with binds.
The logical shifts package a pattern as a covalue or a copattern as
a value. This accounts for the D already present in the pattern.
Logical negation of a value changes only its formula and side.

The [broker](Sessions.hs) uses `cont` to bind the buyer and seller
ports together. Its nested `cont` captures the buyer's reply channel
and binds the receipt that the seller will supply. In [Jermaine](Duploid/Jermaine.hs), the
stream starts at three. The request advances twice and passes five to
the continuation. In `demo`, `liftCoexpr` turns each destructor into a
constructor for requests.

Use `thunk` to store a consumer as a value at `Receiver a` and
`force` to resume it. At `Pole` this value has the same interpretation
as `CoNeg (Up a)`, the covalue of `Up a`. The formulas remain distinct.

### Jermaine and finite stream observations

[Jermaine.hs](Duploid/Jermaine.hs) reconstructs the
[Nat and Stream demo](https://bsky.app/profile/zanzi.bsky.social/post/3msgae4mbxs2g)
using the opposite category for negative types. Choosing the CPS pole
with answer R is our interpretation. The demo leaves that choice open.

A stream of A offers Now returning ↑A and Later returning a stream.
An observation is a finite sequence of Later steps ending in Now
with a continuation k. In the CPS model we can store it as (k,n),
where n counts the steps. The stream object on the negative side is

    Stream A = OP ((A → R) × Nat).

The construction uses the parametrized natural numbers object in V.
For any parameter B, reverse the following arrows in V to obtain
the two destructors in Vᵒᵖ.

    B       → B ⊗ Nat      id ⊗ zero after inserting the unit
    B ⊗ Nat → B ⊗ Nat      id ⊗ succ

Given a negative state Sᵒᵖ with an observation Sᵒᵖ → Bᵒᵖ and a
transition Sᵒᵖ → Sᵒᵖ, the underlying arrows are o : B → S and
s : S → S. Their mediator is

    Op (nnoUniv o s) : Sᵒᵖ → (B ⊗ Nat)ᵒᵖ.

Its two destructor equations are the zero and successor equations
of the recursor in reverse. Uniqueness follows from uniqueness of
parametrized recursion. When V has coproducts this gives the final
coalgebra for Bᵒᵖ & (−). The construction itself needs no product
instance. For Haskell this argument concerns finite observations and
total maps.

The mediator above is `stream`. In the demo B and S are both Nat → R.
For `fromS = stream id (Op (dual succ))`, Now leaves the continuation
alone and Later precomposes it with successor.

The negative arrow `fromS` takes a returned number to a stream.
`give` returns the seed and `liftExpr` maps that result through `fromS`.
In `demo`, `mu` binds the output continuation as `j`.

    demo = runClosed @(Plain Pole) @(Up Number) $ mu \j ->
      later (later (now j)) <| from three
      where
        now = liftCoexpr @(G _) nowS
        later = liftCoexpr @(G _) laterS
        from seed = liftExpr @(G _) fromS (give seed)

The request is a coexpression with input formula `G (Stream Nat Nat)`.
`liftCoexpr @(G _)` embeds the new input with `G` so consecutive requests agree on
the intermediate formula.
The two destructors act in reverse on requests. `now j` pairs the
continuation with zero, and each `later` increments the count.
Here `request <| producer` composes the command with the stack.
The producer sends five to `j`.

This representation works because Later has one recursive successor.
It does not provide a general interpretation of recursive codata.

### Sequents and whole-context abstraction

These research notes describe the retired open-sequent prototype.
The names and code fragments below record its design. The current
SMC API uses a single context. [Props.SMC](../Props/SMC.hs) tests
the effect order of the underlying tensor pairing.

In the prototype, `Sequent p d g h` keeps the variable ids in both
contexts. Write X = V (Mul g) and Y = V (Mul h). When p
has both representations, a sequent has three equivalent views.

    X → p % Y      ≅      p X Y      ≅      p %% X → Y
    sequentToTerm          Sequent           sequentToCoterm

`sequentToTerm` packages all outputs and keeps each input variable in scope.
`sequentToCoterm` packages all inputs and keeps each covariable in scope.
The result types of `termToSequent` and `cotermToSequent` supply the original
contexts, since the tensor alone cannot recover their ids.

A singleton context contributes just its object. With one output,
the sequent carries the same arrow as an SMC term. The experiment
uses its own `Sequent` wrapper so SMC can represent the result of a
term directly. A coterm has one anonymous input. In the stream example
the output category is Vᵒᵖ, so a coterm is an ordinary arrow of V
going the other way.

The prototype reserved `Consumer` and `Command` for the dialogue interpretation.
With input tensor X and output tensor OP Y, a sequent over `Pole`
amounts to X ⊗ Y → ⊥. Currying gives X → ¬Y, a consumer of Y.
For an empty output context this is X → ¬I, a command.

For the pairing X ⊗ Y → ⊥, `sequentToTerm` uses `curryDual`. The coterm
returned by `sequentToCoterm` is the opposite of Y → ¬X, obtained by first
exchanging X and Y and then using the same currying operation.
This is the connection with μ and μ̃ when the side being abstracted
consists of the bound port alone.

The System L binders can also leave other ports on the bound side
free. The original dialogue `cont` starts with all free ports in
one context. Its pattern binder isolates the selected port Y and
leaves the others in X. Only then does `curryDual` abstract Y. A
general adjunction supplies the two transposes above. Moving extra
ports across the sequent would require additional structure.

The structural rules operate on the output context in the opposite
category. This lets `letOut` reuse `BindVar` and `coTensor` reuse
`Merge`. An unused output needs a monoid and sharing an output needs
a commutative monoid. For the pole, these requirements become a
comonoid and a cocommutative comonoid in V, respectively.

### Abstracting one port of an open sequent

The prototype separates focusing from abstraction.
`focusOutput` and `focusInput` select
an occurrence by id on one side and put it last. For example, given
outputs Δ containing port n of type B, let D be the tensor of Δ with
n removed. Then `focusOutput @n` gives a `FocusedTerm` with the other
outputs still in scope. Its output tensor is D ⊗ B, or just B when
there are no other outputs. In that case `Q.asTerm` wraps the arrow
as an ordinary `TermP`. Dually, `focusInput @n` gives a
`FocusedCoterm`. The test helpers `isolateOutput` and `isolateInput`
restore the explicit unit for the pairing calculation.

The focus uses the first id above the remaining context, or zero when
empty. This keeps the context sorted even when focusing an older port.
The slot is anonymous. Its id may coincide with the next binder, so
only the residual contexts are merged in a cut. The synonyms express
the shape of the judgement without enforcing a focusing discipline.

`Minus` computes the remaining context. Requiring its union with the
singleton to recover the original context rules out a missing id.
`Unmerge` keeps the two parts disjoint. Since the input is contravariant
and the output covariant, we use `lmap unmerge` and `rmap merge`.
This needs only profunctoriality and the structural permutations.

Now suppose we want to abstract B alone. Applying `index` gives
X → U(D ⊗ B). To keep D free as an ordinary input we would need

    p X (D ⊗ B) ≅ p (X ⊗ T D) B

for some way T of moving outputs to inputs. Even the identity adjunction
on Set with cartesian product fails this test. Take X = B = 1 and
D = Bool. There are two functions on the left and exactly one on the
right for any choice of T Bool.

For `Pole` the outputs live in the opposite category. Writing D and Y
for their underlying tensors in k, we get both abstractions directly.

    abstractOutput    X → ¬(D ⊗ B)    ≅    X ⊗ D → ¬B
    abstractInput     Y → ¬(G ⊗ A)    ≅    Y ⊗ G → ¬A

One derivation starts with `index` or `unOp . coindex` and uses
`linDistInv` to move the remaining ports across. The prototype instead
opens the `Pole` to expose the command. After isolating an output we
already have X ⊗ (D ⊗ B) → ⊥. After isolating an input we exchange
the two sides to get Y ⊗ (G ⊗ A) → ⊥. Both now use the same operation.

    abstractCommand : (X ⊗ (R ⊗ A) → ⊥) → (X ⊗ R → ¬A)
    abstractCommand f = curryDual (f . associator)

As in `cont`, the binder arranges the free ports and `curryDual` abstracts
the last port. The choice between μ and μ̃ determines which occurrence
to isolate and how to order the blocks. This is the movement supplied more generally by a
[dialogue chirality, Definition 1.2](https://arxiv.org/pdf/2502.13033#page=9).
`Dialogue` suffices here without IsoMix or involutive negation.

To retain both named contexts, generalise the result of the pairing.

    Pairing R X (OP Y)  ≅  X ⊗ Y → R
    Pole X (OP Y)     ≅  Pairing ⊥ X (OP Y)

The prototype returns `Sequent (Pairing (Dual a)) d g h`, with just
the bound occurrence removed. For input abstraction we swap the free
blocks back after currying so that inputs always come first. The same
id can occur on both sides because we never union the two contexts.
The binding depth stays unchanged.

Since `Pairing R` is a profunctor, `letOut` still substitutes for a
free covariable. One test abstracted an input and rewired a remaining
output. Another abstracted an output and supplied the last free output
with `letOut`. With the output context empty, `asInputTerm` supplies
the right tensor unit to recover an ordinary SMC consumer with the
original input ids. We can then use `cut` directly.

### Consumers as coterms with effects

[PairingP](../../src/Proarrow/Profunctor/Instance/Pairing.hs) generalises
both the result and the arrow of a pairing. For this comparison,
fix a dialogue category k, a profunctor p on k, and write
Y for the tensor of the free variables.

    PairingP p R A (OP Y)  ≅  p (A ⊗ Y) R
    Pairing R              =  PairingP (~>) R
    ConsumerP p d g a      ≅  p Y (Dual A)

At R = ⊥, `fromPole` and `toPole` convert between `Pole` and
`Pairing R`. The pole uses `Dual` to curry either input even when k
lacks arbitrary internal homs. Currying and exchange then identify
the pure pairing with a consumer. This can fail for other profunctors.
Take `Writer` in `CPS Bool` and let A, Y and the log all be Bool.
Ignoring bottoms and the final unit argument, we have

    consumer    Bool -> (Bool, Bool -> Bool)
    pairing     (Bool, Bool) -> (Bool, Bool)

The consumer can log Y before receiving A. The pairing can log A
itself. There are 64 total consumers and 256 total pairings.
Tensor strength gives a map from consumers to pairings by carrying
A alongside the effect and then evaluating. It cannot reach the
pairing that logs A.

### Pairings as an adjunction

The pairing itself has two transposes when k is symmetric closed and
p is representable. Only the input category needs the tensor, so the
answer R can live in another category.

    p (A ⊗ Y) R  ≅  A → (Y ⊸ p % R)
                 ≅  Y → (A ⊸ p % R)

In Hask, take `PairingP (KleisliForget p) (KL r)` for a promonad p
representing m. Each transpose sends its argument a to `a -> m r`,
with one landing in the opposite category. Composing them gives
`(a -> m r) -> m r`, the type of `ContT r m a`.

In [Transform](Duploid/Transform.hs), `chooseBoth` calls its continuation
once with False and once with True. Running `twice chooseBoth` visits
all four pairs. The continuation logs the pair each time it runs,
so the log records the order of the four calls.

### Recovering the original consumer

There is an exact coterm representation using profunctor composition.

    type CotermP q d h a = Sequent q d '[ '(0, a)] h

    ConsumerP p d g a
      ≅ CotermP (Pole :.: Op p) d (OppCtx g) a

Indeed, corepresentability of the pole and the co-Yoneda lemma give

    (Pole :.: Op p) A (OP Y)
      ≅ Op p (OP (Dual A)) (OP Y)
      ≅ p Y (Dual A)

`consumerToCoterm` pairs `corepUniv` with the original effect.
`cotermToConsumer` uses `coindex` and the profunctor action to absorb
the intermediate arrow. The reverse round trip is up to the coend
equations for profunctor composition. The `(:.:)` constructor can hide
different intermediate objects. Neither direction needs strength.

This identifies the representations while leaving two operations
to distinguish. `(|-)` postcomposes a term with a pure target arrow.
The prototype’s dialogue cut combines two effectful computations, running the consumer
first and merging their contexts.

### Effects on both sides of the pole

The dual calculation uses representability.

    (p :.: Pole) X (OP B)  ≅  p X (Dual B)

Take B = D A. A term of type `Up a` is represented by D D A, so it
can expose a port for a continuation of A. In the prototype,
`toPoleTerm` appends `repUniv` and `fromPoleTerm` absorbs the pole
with `index` and `rmap`. No identification of D D A with A is needed.

[Dialogue.hs](Duploid/Dialogue.hs) checks these maps for any negative
formula B, taking the output of the composite to be `C Pole B`. Only
the right factor needs to be representable. The inverse laws use
coend equality: `m :.: k` and `rmap (index k) m :.: repUniv` can have
different intermediate objects. The logging example compares their
observable results after applying `fromPoleTerm`.

This is the consumer side of the [pairing comparison](#consumers-as-coterms-with-effects).
With `p :.: Pole`, p produces the indexed result before it receives the
other input. With `PairingP p`, p receives both inputs together.

The common operation behind the two cuts is profunctor composition.

    composePorts :: TermP p dx g a -> CotermP q d h a -> Sequent (p :.: q) d g h
    composePorts (MkTerm t) (MkTerm k) = MkTerm (t :.: k)

The implementation also accepts different syntax for the same wire.
With a pure coterm, `postcompose` reduces the composite by `rmap`,
recovering `t |- k`. With a consumer, we can build a sequent with
effects on both sides.

    type Interaction (p :: CAT k) (q :: CAT k) = p :.: (Pole :.: Op q)

    composePorts t (consumerToCoterm k)

Here t produces A and k consumes A. Alternatively, if t is a
computation of type `Up a` and k a continuation of A, we can put the
pole on the left and reassociate.

    reassociate (composePorts (toPoleTerm t) (opTerm k))

These are different typings of the two ends. Reassociation only
changes the parentheses. It does not choose an evaluation order.

In general an interaction contains, for some A and B,

    t : p X A       f : A ⊗ B → ⊥       c : q Y B

When both effects live in the same monoidal profunctor, we can
interpret this as a command in either order. The two interpretations
use the following tensors before merging the contexts.

    consumerFirst    c ** t    followed by f . swap
    producerFirst    t ** c    followed by f

For the first construction, `consumerFirst` recovers `cut k t` by
the definition of `corepUniv` for the pole. For the second,
`producerFirst` recovers `cut t k` by the definition of `repUniv`.
The computation t is itself the consumer of the continuation k.

The prototype paired CPS arrows with a list of events. On a single
interaction both orders computed (x + 1) − y, with opposite logs.
For distinct p and q, composing the ports still works. Interpreting
both effects together needs a choice of how to combine them. One test
took q to be the hom profunctor and eliminated it by postcomposition,
leaving the producer's log intact.

### Cut when the pole carries the effects

When both outer profunctors are hom, the whole interaction reduces to
one `Pole`. Compiling `give` with `cbpv` gives the universal
element of the pole. In an open sequent the experimental cut uses
that element while keeping the output scope separate. The ordinary
SMC cut combines two input scopes.

    x Q.|> k = lmapT corepUniv x |- k

If we have a consumer c instead, the test helper `opTerm` presents its
arrow Y → ¬A as a coterm OP (¬A) → OP Y. The result keeps the two
contexts separate.

    cutPole :: Wire d g a -> Consumer d h a -> Sequent Pole d g (OppCtx h)
    cutPole x c = x Q.|> opTerm c

The pairing on X ⊗ Y first applies the two arrows, then exchanges
their results and evaluates the consumer. There is no existential
intermediate object. The two sides can both use id 0, even for
different types.

If the contexts name variables in the same scope and admit `Merge h g`,
`mergePole` splits the combined context into Y ⊗ X and swaps the two
blocks before applying the pairing. Naturality of symmetry cancels
the two swaps, giving the original cut.

    mergePole (cutPole x c) = cut c x
    mergePole (cutPole k t) = cut t k

In the second line k is a continuation of A and t is a computation
of type ¬¬A. The cut is at ¬A. The prototype tested independent variables,
a shared variable, and the negative cut.

### Cut with free variables and covariables

Both premises can also stay open.

    cutOpen
      :: (Dialogue k, Ob a, Merge g i, CoMerge h j)
      => Sequent (Pairing (Dual a)) d g h
      -> Sequent (Pairing a) d i j
      -> Sequent Pole d (Union g i) (Union h j)

For a consumer f and a producer t, the command before context merging is

    (G ⊗ I) ⊗ (H ⊗ J)  →  (G ⊗ H) ⊗ (I ⊗ J)  →  ¬A ⊗ A  →  ⊥
                       swapInner              f ⊗ t     applyDual

Here G, I, H and J denote the four context tensors. `dimap` applies
the same input and output merging maps used by term and coterm
tensor. Sharing is checked separately on each side. Equal ids across
the two sides do not connect wires.

In the CPS example, abstracting an output of type OP A gives a consumer
of A. A second command uses an input of type ¬A as a continuation.
Abstracting that input gives a consumer of ¬A. We can cut at ¬A,
then abstract another output of the resulting command. This uses
¬¬A directly, without identifying it with A. Abstracting two ports
of the same underlying type A would give two consumers of A and
would not by itself supply a cut.

### Sequencing and recovery with two exits

The example below takes a character and an upper
limit. Its two exits receive an integer and an error string. In plain
CPS, the two compositions amount to

    boundedDigit c limit ok bad =
      readDigit c (\n -> checkLimit limit n ok bad) bad

    digitOrZero c limit ok =
      boundedDigit c limit ok (\_ -> ok 0)

Here is the actual wiring in the prototype.

    boundedDigit = cutOpen (abstractOutput @2 readDigit) (abstractInput @2 checkLimit)
    digitOrZero  = cutOpen (abstractOutput @1 boundedDigit) (abstractInput @2 useZero)

The first cut connects the local success exit to the input of
`checkLimit`. Both stages share failure exit 1. The second cut
connects that failure exit to the error input of `useZero`. Both
paths now share success exit 0. Sharing uses the CPS model's copying
structure on continuations. The program takes only one exit per run.

The ids on the two ends of a cut need not match. They also determine
the tuple order within each premise. In `readDigit` the exits arrive
as `(bad, ok)`, in `checkLimit` as `(ok, bad)`. This is a concrete
place where naming the ports in the source would help.

The second version uses explicit variables for the character and limit
and identity coterms for the two exits. `connect` names both ends of a
local cut with Haskell lambdas.

    boundedNamed :: Q.Sequent Pole 2 Args Exits
    boundedNamed =
      connect
        (\next -> SMC.lmapT parse (var @0 @(Input Char)) Q.|- Q.coTensor next failureExit)
        (\n -> SMC.lmapT validate (n SMC.** var @1 @(Input Int)) Q.|- Q.coTensor successExit failureExit)

`connect` gives the first callback a coterm for OP (¬A) and the
second a term for A. Each callback builds a command one level deeper.
The binder abstracts both local ports and cuts at ¬A.

Both primitives see success first and failure second. The order of
arguments to `coTensor` fixes that interface independently of the
context order. In `recoverNamed` the local cut redirects failure to
`fallback`, which returns zero through the shared success exit.
The prototype compared both versions at both exits and after recovery.

### Polarised normal forms

[PolarisedNorm.hs](Duploid/PolarisedNorm.hs) instantiates this model with
V = `NORM cs`, C = `OPPOSITE (NORM cs)` and the uncurried profunctor
`Pole @(NORM cs)`. Write D for `Dual`. A command with endpoints A in V
and Bᵒᵖ in C has three equivalent presentations.

    V(A ⊗ B, D I)  ≅  V(A, D B)  ≅  C((D A)ᵒᵖ, Bᵒᵖ)
        Pole             index             coindex

The same normalizer therefore handles all four combinations of
duploid endpoints. For an arrow X → Y, shift a negative source down
and a positive target up. The table gives the two inputs to the
uncurried command, whose answer is always D I.

| Source / target | P B | N Bᵒᵖ |
| --- | --- | --- |
| P A | A ⊗ D B | A ⊗ B |
| N Aᵒᵖ | D A ⊗ D B | D A ⊗ B |

Here `Neg` in the Haskell duploid implementation means the negative
endpoint after any necessary shift. It is different from the logical
negation ¬ that just changes sides.

For Sums and MixSums the positive and negative connectives line up
as follows.

| V | C |
| --- | --- |
| A ⊗ B | Aᵒᵖ ⅋ Bᵒᵖ = (A ⊗ B)ᵒᵖ |
| I | ⊥ = Iᵒᵖ |
| A + B | Aᵒᵖ & Bᵒᵖ = (A + B)ᵒᵖ |
| 0 | ⊤ = 0ᵒᵖ |

For instance, a command offering a choice between two negative
outputs is a pair of commands with the same positive input.
Use `coindex` to pair their arrows in C, then `cotabulate` to return
to commands. In V, applying `index` to this result gives exactly
[the consumer pairing](Duploid/Additives.md) into D(A + B).
This is why the negative product requires no extra row constructor.
The existing duploid instances also allow mixed endpoints. For example
the product of P A and N Bᵒᵖ is N (D A + B)ᵒᵖ, while their coproduct is
P (A + D B).

### A mixed cut using only shifts

Even shifts alone witness the failure of unrestricted reassociation.
Take X = P A and the following three consecutive arrows.

    f = unup ◦ undown  : ↓↑X → X
    g = up             : X → ↑X
    h = up • down      : ↑X → ↑↓↑X

The middle objects have opposite polarities. Write η for
`doubleNegInv`. Applying `index` to each composite gives arrows
D D A → D D D D A. In continuation notation they are

    (h ◦ g) • f    D D (η_A)    λx y. x (λa. y (λk. k a))
    h ◦ (g • f)    η_(D D A)    λx y. y x

The first command calls x first, the second calls y first. The tests
verify both identifications and their inequality at a generating atom
in all four signatures. IsoMix identifies the units but leaves this
choice intact.

### A mixed cut using only products and coproducts

One positive atom X = P A suffices. Form the negative product
B = X & X and the positive sum S = B + X. Consider

    f = fst       : B → X
    g = id &&& id : X → B
    h = lft       : B → S

There are no explicit shifts, generating arrows or units here.
The diagonal law still gives g • f = f &&& f. Nevertheless

    (h ◦ g) • f  ≠  h ◦ (g • f).

To see why, put U = D A + D A. Then B = N Uᵒᵖ and S = P (D U + A).
The command inputs are x : D U and y : D (D U + A). Write L and R
for the two tags. In continuation notation the three commands are

    f x k = x (L k)
    g a u = case u of { L k → k a | R k → k a }
    h b y = y (L b)

A positive cut passes a continuation to its left operand. A negative
cut passes a consumer to its right operand. Substitution gives

    ((h ◦ g) • f) x y = x (L (λa. y (L (λu. g a u))))
    (h ◦ (g • f)) x y = y (L (λu. case u of
                                     L k → x (L k)
                                     R k → x (L k)))

In the first command x chooses whether to supply an a before y
receives the left tag. In the second y receives that tag before
either branch asks x for an a. For example, with Boolean answers
in sets, let x always answer True and y always answer False.
This separates the two commands in Dialogue.

The distinction also survives IsoMix. In the first command the
call to y captures a through the two branches of g. In the second
the call to x uses the local k of each branch. Neither call can
factor out of its binder. There are no empty tables. Thus the
[ordinary factoring rules](Duploid/AdditiveIsoMix.md#the-common-factor-law)
leave different outer calls.

[PolarisedNorm.hs](Duploid/PolarisedNorm.hs) checks this inequality,
its dual with a codiagonal, and variants with the unique map to
the terminal object or from the initial object, in both additive
signatures. The unit tests also check the corresponding uniqueness
equations before comparing the bracketings.

The obstruction is precisely a PN rotation. The first arrow is a
linear projection, while the last is a thunkable injection. The
sufficient conditions for the missing rotation run the other way
round, requiring a thunkable first arrow or a linear last arrow.
The NN, NP and PP rotations remain valid.

Consequently interpreting the ordinary bicartesian generators by
these duploid operations does not descend to bicartesian arrows.
Even before saturation, forgetting the bracketing would identify
two distinct commands. This argument concerns the mixed duploid.
Products in C and coproducts in V still obey their ordinary laws.

### The Blass problem and polarised strategies

There is a published version of this very example. See Clairambault,
[A Tale of Additives and Concurrency in Game Semantics, §2.2, Figure 2](https://pageperso.lis-lab.fr/pierre.clairambault/papers/mall.pdf#page=6).
Read the sequents as arrows by dualising the left formula. The two
cut trees use the same path

    ⊥ & 1  —snd→  1  —diag→  1 & 1  —rgt→  1 + (1 & 1).

Here 1 is the tensor unit and ⊥ its negative counterpart. The paper
compares sequential Blass strategies. Our test `figure2Commutes`
interprets the path in the induced duploid with implicit shifts.
These are different constructions with the same competition between
a visible action on the left and one on the right. Composition in
the underlying dialogue category remains associative.

The following are results of [our tests](Duploid/PolarisedNorm.hs).
The last three rows use the left projection and injection above.

| Do the bracketings agree? | Dialogue | IsoMix |
| --- | --- | --- |
| Figure 2 | no | yes |
| A = I | no | yes |
| A = I + I | no | no |
| A a generating atom | no | no |

For A = I in IsoMix, both the payload A and its consumer D A
are units. The call to y can move out past the binder for a.
Conversely the call to x is the same in both alternatives and
uses no non-unit local port. Both orders factor to the same two
independent calls. With A = I + I the received tag affects what
the continuation is given, so that factoring step fails. This
gives an atom-free test that still distinguishes order in IsoMix.

#### What the literature supplies

* Laurent and Tortora de Falco's
  [Slicing polarized additive normalization](https://perso.ens-lyon.fr/olivier.laurent/slice.pdf)
  gives polarised sliced proof nets. Its injectivity theorem concerns
  the fragment corresponding to simply typed lambda calculus with
  pairing. It does not settle equality for our two signatures.
* [Clairambault, §§4.2–4.4 and Appendix B](https://pageperso.lis-lab.fr/pierre.clairambault/papers/mall.pdf#page=23)
  gives a more direct comparison. Moving negative formulas across the
  turnstile presents MALLP as multiplicative additive tensorial logic,
  with D A = ↓(A⊥). This is exactly where the distinction between
  changing sides and applying D matters. In his arenas, sums take
  disjoint alternatives, tensor pairs initial choices and 0 has none.
  Compare the input rows of [Rows.hs](Duploid/Rows.hs).
  Theorem 27 omits additive units. Figure 9 explains why ordinary
  exhaustivity fails under decomposition with units, and Theorem 41
  uses local exhaustivity to obtain full completeness with units.

Full completeness gives definability of strategies. A correspondence
with our equality would also require proving that the translation
reflects equality. The displayed MALLP grammar has no generating atoms,
and no IsoMix equation is assumed. The [atom-free comparison with
empty tables](Duploid/Additives.md#empty-tables-and-local-exhaustivity)
already shows a loss of information in LocExAr, before the subsequent
relational collapse.

## Deriving the double-negation comparisons

`Examples.Duploid.Negation` implements the unary negation fragment of
[Mihejevs and Hedges, figures 7–9](https://arxiv.org/pdf/2512.07511#page=16).
The rules give the typing. The β and η equations below are hypotheses
we can test independently of the two-sided model.

Write a cut as ⟨expression | pattern⟩ in both polarities. At negative
types this puts the coterm first. A command with one free expression x
and one free pattern α thus reads from x to α on the positive side
and from α to x on the negative side in ordinary sequent order.

Use i for the introduction that changes sides, m for its matching
binder, E for the expression binder and P for the pattern binder.

| Focus type | i producing this type | m consuming this type | E | P |
| --- | --- | --- | --- | --- |
| positive | ∼ | match | μ+ | μ̃+ |
| negative | ¬ | comatch | μ̃− | μ− |

Thus N means the appropriate negation at each step. For positive A
the two commands, with free ports x and α, are

    A → ∼¬A     ⟨∼(¬x) | α⟩
    ∼¬A → A     ⟨x | match{∼y ⇒ ⟨y | comatch{⟨z | α⟩ ⇒ ¬z}⟩}⟩

For negative B exchange ∼ with ¬ and match with comatch. In ordinary
arrow order wrapping now gives ¬∼B → B and unwrapping gives B → ¬∼B.
The maps need no shifts. The μ binders enter when composing commands
f and g at a shared type, as ⟨E α.f | P x.g⟩.

### Which equations suffice?

Use linear substitution for the two binder β rules. When both apply,
choose one priority. The principal connective β rule is

    ⟨i(e) | m x.c⟩ = c[e/x].

Write W for wrapping and U for unwrapping, in expression-first notation.
W followed by U reduces to ⟨x | α⟩ by binder β and two principal β
steps under either priority. U followed by W needs more care.

**Expression binder first.** Propagating the continuation into U gives

    ⟨x | m y.⟨y | m z.⟨i(i(z)) | α⟩⟩⟩.

Assume pattern η, m z.⟨i(z) | p⟩ = p for fresh z. To expose the
inner instance, replace ⟨i(i(z)) | α⟩ by the β-equivalent

    ⟨i(z) | P w.⟨i(w) | α⟩⟩.

Contract inner η, substitute y for w by binder β, then contract outer
η. This needs pattern η at a bound pattern as well as a covariable.

**Pattern binder first.** Substitution instead gives

    ⟨i(i(E α.U(x,α))) | β⟩.

Define π(e) = E α.⟨e | m y.⟨y | α⟩⟩. Expanding π(π(x)) and firing
the inner expression binder against the match gives E α.U(x,α).
Consequently the displayed command is β-equivalent to

    ⟨i(i(π(π(x)))) | β⟩.

Expression η, i(π(e)) = e, first at π(x) and then at x, suffices.
Restricting this equation to variables alone would leave a gap.

These are equational proofs using β in both directions under binders.
The tests check the intermediate shapes and both η arguments. They
do not assert that a directed evaluator reduces both sides to identity.
In particular, the second proof uses a projected expression, which
may be outside a value-restricted η rule. Neither proof justifies
unrestricted η for effectful terms, naturality of the comparisons,
or a general rule commuting arbitrary cuts. Keep the two negations
distinct in the free syntax until the intended η rules are fixed.

## Can the comparison maps cross a mixed cut?

Use ordinary arrow order and write f ; g for executing f first.
By [Munch-Maccagnoni, Definition 2](https://guillaume.munch-maccagnoni.fr/files/duploids.pdf),
thunkability of f and linearity of h each suffice for

    (f ; g) ; h = f ; (g ; h).

Only intermediate polarities P then N need checking. Every positive
comparison is already linear by its source, and every negative comparison
is already thunkable by its target.

### Wrapping acts by substitution

Assume the usual binder β steps at a variable and at a value, including
the dual steps for covalues. Specifically i(i(x)) must be admissible
for substitution as a value (dually a covalue). Also assume composition
is the hygienic cut of two binders and equations hold under these binders.
These operational hypotheses go beyond the typing rules.

For positive x let v = i(i(x)) and W = ⟨v | α⟩. For any command G
with input y, W ; G is ⟨E α.⟨v | α⟩ | P y.G⟩. Eliminating E and
then P gives G[v/y]. Eliminating P first would initially substitute
the bound expression E α.⟨v | α⟩, so that strategy also needs binder
η or a value rule exposing v. No such choice is needed if we take
the expression-first rule here.

Now let H be an arbitrary further command. Rename bound ports apart.
The free y occurs only in G. Substitution through the syntax of the
outer cut therefore gives

    W ; (G ; H) = (G ; H)[v/y] = G[v/y] ; H = (W ; G) ; H.

This proves thunkability without moving any two effects past one
another. With negative x the expression is a coterm, so wrapping
is last in ordinary arrow order. The same proof substitutes into
the free output of H, giving (G ; H) ; W = G ; (H ; W). Thus negative
wrapping is linear. No negation η was used for wrapping.

### Unwrapping inherits the property

Assume both composites above are identities in the duploid quotient.
For positive W : A → D and U : D → A, precomposition by W is injective.
Indeed U ; (W ; t) = (U ; W) ; t = t by PP associativity. For any g,h,

    W ; ((U ; g) ; h) = (W ; (U ; g)) ; h = g ; h
    W ; (U ; (g ; h)) = g ; h.

The first line uses thunkability of W and PP associativity. Cancel W
to obtain thunkability of U. Reverse arrows and use NN associativity
to obtain linearity of negative unwrapping. This step uses both inverse
equations, so the β-only result by itself does not give this proof.
It also avoids assuming a commuting conversion for arbitrary matches.

### A control experiment

In the CPS Bool model the comparison is identity on the underlying
object. To check how much this matters, the test enumerates the 256
total functions f : Bool → (Bool → Bool) → Bool. For each, test the
missing PN rotation against every opposite effect and all 16 binary
Boolean middle commands, at all four input pairs. Test both orientations.
Exactly the four functions of the form f x k = k (u x) pass on each
side. This is a finite check on Boolean ports only. It tests the model,
independently of the syntactic argument above.

Invertibility alone fails even here. The arrow f x k = not (k x)
composes with itself to the identity. With a last arrow that always
answers False, the two bracketings give True and False. The dual
example uses an always-False first arrow. Flipping the argument instead,
k (not x), passes every check.

Thus the comparisons can safely reassociate under the stated substitution
and inverse equations. This is conditional on those equations being sound
in the intended calculus. It does not prove unrestricted η or identify
the two objects definitionally.

## Negation on arrows

There is a useful auxiliary category in the unary fragment. Orient
everything from the free expression to the free pattern. Write ; for
composition in this order throughout this section. On positive objects
this is ordinary arrow order. On negative objects it is the opposite
order. A command between opposite polarities in this notation has two
inputs or two outputs in sequent order. It is not a mixed duploid arrow.

Fix expression-first β at the binder overlap. In this fragment composing
f with g amounts to substituting P x.g for the unique free pattern of f.
Associativity follows by going down that pattern branch twice. In detail,

    plugP (plugP f (BindP g)) (BindP h)
      = plugP f (BindP (plugP g (BindP h))).

This follows by induction on the pattern of f, including the Match
and BindP cases. The left identity uses binder β at a variable, the
right identity uses binder η. Work modulo the congruence generated by
these equations and the specified negation β and pattern η. This
argument does not reassociate an arbitrary PN cut.

### One layer suffices

Let I_A and R_A be the commands introduce and eliminate in the test.

    I_A : A → NA       ⟨i(x) | α⟩
    R_A : NA → A       ⟨x | m y.⟨y | α⟩⟩

In this auxiliary category I_A ; R_A = id by β. R_A ; I_A has
pattern m y.⟨i(y) | α⟩, hence equals id by pattern η at a covariable.
Define

    Nf = R_A ; f ; I_B                  for f : A → B.

Here N(id) = id uses η. In Nf ; Ng the adjacent I_B ; R_B cancel
by β, giving N(f ; g). Translating back to sequent order reverses
composition exactly once. For positive f : A → B we obtain ¬f : ¬B → ¬A,
and for negative f : B → A we obtain ∼f : ∼A → ∼B.

The earlier comparisons are W_A = I_A ; I_NA and U_A = R_NA ; R_A
by binder and connective β. Expanding the definition gives

    N²f = U_A ; f ; W_B
    W_A ; N²f = f ; W_B
    N²f ; U_B = U_A ; f.

The last two equations use only the β cancellation W ; U. The other
cancellation U ; W uses η. There is also coherence at triple negation,
N(W_A) = W_NA, by cancelling R_A ; I_A. Dually N(U_A) = U_NA.
In ordinary order W on the negative side points from ¬∼B to B.
Thus W gives the unit and counit of a contravariant equivalence of
the positive and negative full subcategories of this unary quotient.

### Scope of the result

The tests use two distinct syntactic generators and check their order,
both one-layer cancellations, both naturality squares and the triple
comparison on an introduced input, starting at each polarity. The
proof uses equations under binders. It does not claim normalization
or confluence for a larger language.

For the intended V and C we must also show that N sends thunkable
positive maps to linear negative maps and conversely. This needs
commands with two free expressions (a positive input and a negative
output) or two free patterns (the reverse). Cmd has one of each.
For example, the auxiliary I_A cannot be used as a duploid arrow
to invoke the earlier cancellation argument. A useful next test is
to extend the substitution argument to such open commands and check
whether moving a single port across the boundary respects cut on
the other port.

## Mixed cuts and the two free ports

Keep the expression-first convention from the previous section. At a
positive cut the expression is on the left in sequent order. At a
negative cut it is on the right. Consequently changing the shared
polarity and reversing the two commands preserves the expression side
of the binder overlap.

| Arrow | Free input | Free output |
| --- | --- | --- |
| P → P | expression | pattern |
| P → N | expression | expression |
| N → P | pattern | pattern |
| N → N | pattern | expression |

### A local calculation in open syntax

Assume hygienic linear substitution under binders, congruence, expression
priority, and the same β and η equations as above, now with spectator
ports. Denote the expression binder by E and the pattern binder by P.
Take C with free pattern α and D with free expression x. Each also
has an arbitrary remaining port. Cutting gives

    ⟨E α.C | P x.D⟩ = C[α := P x.D].

To change the type of a free pattern from A to NA, substitute the
pattern P y.⟨i(y) | α'⟩ for α. To change the type of a free expression,
use ⟨x' | m x.D⟩. These are precisely the I and R actions from above.
Cutting the changed ports gives, with fresh names,

    C[α := P y.⟨i(y) | P x'.⟨x' | m x.D⟩⟩]
      = C[α := P y.⟨i(y) | m x.D⟩]
      = C[α := P y.D[y/x]].

This is the original cut up to renaming. It uses binder β on an
introduced variable and principal negation β. It never exchanges two
arbitrary cuts.

There is a separate issue at the two remaining ports. Changing a free
pattern commutes with the displayed substitution by freshness. For an
expression port z, compare the two orders after supplying i(z) to
the new port. Both give the original command by match β and ordinary
substitution. This test reflects equality **if pattern η holds with
the other ports still free**. Indeed, abstract the new port as a
pattern p and expand p to m z.⟨i(z) | p⟩. Equality on introduced
arguments then gives equality of the expansions, and η contracts
both. This also handles two expression ports by probing both. Binder
η recovers the open command from its abstraction.

So β and substitution suffice at the shared port. Extensionality
at open patterns is the additional hypothesis used at the boundary.
This is a conditional equational argument, not a derivation of open
η from typing, nor a reduction strategy that moves matches around.

### Why this exchanges thunkability and linearity

Write M for changing both free ports and reversing their order. The
calculation gives M(f ; g) = M g ; M f with the opposite cut polarity.
It preserves each individual cut tree. Applying it to

    (f ; g) ; h = f ; (g ; h)

gives

    M h ; (M g ; M f) = (M h ; M g) ; M f.

To quantify over *all* probes, the port changes must be reversible.
On either port undo I with R and vice versa, by the one-layer β and
open η equations. Equivalently, two reversals transport endpoints
by the double-negation comparisons, which are linear and thunkable
under the earlier hypotheses. Thus arbitrary probes can be transported
back across the changed interface. A thunkable first arrow becomes
a linear last arrow, and conversely. This is the restriction needed
for the value and context categories. No blanket PN rotation follows.

### Independent implementation for Dialogue

`Examples.Duploid.Dialogue.mirror` handles all four cases for the
duploid induced by any lawful Dialogue K. It swaps P a with N (OP a).
Underlying every arrow is a pairing p : A → D B. In the four cases
the arguments A and B are respectively (a, D b), (a, b), (D a, D b)
and (D a, b) in table order. Reversal is just transpose of p.

For a positive cut of f followed by g, its underlying pairing is
D(transpose g) ∘ f. Transposition gives transpose f ∘ transpose g
by naturality. That is the negative cut of the reversed arrows.
The other equation follows by involutivity. This proof needs no
extra syntax equations. Transposition also exchanges the two universal
arrows, giving M(up) = undown and M(unup) = down at mirrored objects.

The CPS Bool tests exercise all eight polarity triples with asymmetric
mixed probes, compare both mirror directions for every Boolean effect,
and check both shift equations. They preserve the two distinct answers
of the earlier nonassociative example. These are tests of the model.
The separate syntax test in
`Examples.Duploid.Mixed` uses Haskell functions for binders, leaving
the original unary Cmd intact. It compares changing ports before and
after a cut between two opaque generators. For all four combinations
of remaining ports it checks the generator order and the three distinct
port names after probing. The test exercises β on these probes. It
does not assume η in the evaluator or prove that the probes reflect
equality. The examples use each port once by construction, although
ordinary Haskell functions do not enforce linearity.

## Tensor, par and moving a port

Given a contravariant equivalence, transport the positive tensor to
the negative category. Write ¬ for the positive-to-negative direction
and ∼ for its inverse.

    B ⅋ C = ¬(∼B ⊗ ∼C)                  ⊥ = ¬I

On arrows, apply ∼ to both arrows, tensor them, then apply ¬. The
two reversals restore covariance. In the symmetric case the order
shown is a choice of convention. For V = K and C = Kᵒᵖ this is
already the Monoidal (OPPOSITE k) instance, including its associators
and unitors. In particular we need no new par generators. The existing
single-category Par a b = Dual (Dual a ** Dual b) instead represents
↓(↑a ⅋ ↑b) in V. Here ↑ and ↓ are the two shifts, not ¬ and ∼.

### What the adjunction does not supply

A natural bijection for moving a port is extra structure.

    χ : H(X ⊗ U, Y) ≅ H(X, ¬U ⅋ Y)

For example, keep the Boolean continuation adjunction on sets, so
H(X, ¬Y) consists of functions X × Y → Bool. Choose coproduct as the
positive tensor. At X empty and U and Y singleton the left side has
two elements and the right side has one. The adjunction and De Morgan
par alone cannot give χ. In the Dialogue model χ and its inverse are
precisely linDist and linDistInv.

### A computation function in CBPV

The counterexample above even has a natural involutive turn, by swapping
the two arguments of a Boolean pairing. Turning the whole command
therefore does not suffice to move an individual port.

For Pole, write B = OP Y. A command with a distinguished input A
has an underlying pairing

    ((X ⊗ A) ⊗ Y) → Dual Unit.

Precompose with the inverse associator. The same pairing now accepts
X ⊗ (A ⊗ Y), so its type is Pole X (Neg A ⅋ B). Indexing this change
gives linDist. In particular the computation function from a value A
to a computation B can be written as `Neg a :## b`. Its argument is
the first component of the output covalue. This works without Closed.

In SMC, `lamC` uses `boundExpr` to isolate the argument while retaining
X. Application with `applyC` uses the forward associator,
then supplies the argument using `merge` on the two input contexts.
For a fresh variable the two transformations cancel by the associator
laws. Supplying an arbitrary value precomposes the body with that value.
For example, with p taking two bits and returning a bit, these terms
abstract and reapply the second argument.

    fun = cbpv @Pole @A @(Neg A :## Up A) \x ->
      lamC @A @(Up A) \a -> liftExpr @(Up A) p (x,a)
    app = cbpv @Pole @(A :** A) @(Up A) \(x,a) ->
      applyC (liftExpr @(Neg A :## Up A) fun x) a

The negative result already represents the residual outputs as a par.
This handles a distinguished port at the boundary. Selecting an arbitrary
named output still requires routing it to that position.

### Two multiport cuts

In `Examples.Duploid.Multiplicative`, expose the two cut ports first.
For a positive A take

    f : H(X, ↑A ⅋ B)           g : H(A ⊗ U, Y).

Move U across g and take coindex to get ↑A → ¬U ⅋ Y. Apply that
arrow under par with the identity on B to the outputs of f. Reassociate
the outputs and move U back. The result is H(X ⊗ U, Y ⅋ B).
For a negative N take

    f : H(X, N ⅋ B)            g : H(↓N ⊗ U, Y).

Transpose both commands, perform the positive cut in reverse order
and transpose the result. The four spectator ports have the same order
as before. Neither construction uses an inverse to double shift.
The tests compare both against direct continuation passing for 256
Boolean effects and all 16 assignments of the spectator ports.

### Coherence is an independent requirement

[Melliès, Dialogue Categories and Chiralities, Definition 7, diagram (24)](https://ems.press/content/serial-article-files/41280#page=32)
requires moving a tensor to agree with moving its factors. In our
right-hand convention start at H((X ⊗ U) ⊗ V, Y). Moving V then U
must agree with reassociating the input, moving U ⊗ V once, and
reassociating the output to H(X, ¬U ⅋ (¬V ⅋ Y)). With unitors suppressed
and U = V = I, this gives χ_I = χ_I ∘ χ_I. Invertibility forces χ_I
to be the identity, so the unit check is a useful derived regression.

The original DialogueStructures tests for naturality and bijectivity
do not force (24). In CPS Bool, complement the answer after every
linDist and linDistInv. This commutes with precomposition in all three
arguments and cancels in each round trip. Dual is unchanged. The two
complements in doubleNegInvDefault also cancel. Yet two moves complement
twice and one move only once. The experiment checks this witness as well
as the ordinary CPS associativity and unit diagrams. The pole-based
laws below now rule out this counterexample by checking each direction
of distribution against its construction from currying and evaluation.

## A tensorial pole as a representable profunctor

The library uses the symmetric case of
[Melliès, definitions 4 and 5](https://ems.press/content/serial-article-files/41280#page=25).
Choose the answer object D I, where D is the existing Dual family.
There is no second associated object to choose or transport in FREE.

    Pole a (OP b) = K(a ⊗ b, D I)
    Pole % OP b   = D b
    Pole %% a     = OP (D a)

The profunctor action precomposes with a tensor of arrows. The index
of the representation is curryDual and its universal element is
applyDual. Symmetry gives Corepresentable by swapping the inputs
before indexing. Together these give Adjunction Pole using
Proarrow's existing instance. The left adjoint sends a to OP (Dual a)
and the right adjoint sends OP b to Dual b. The unit is doubleNegInv
and unwrapping rightAdjunct gives transpose. Without symmetry the other
representation would need its own justification.

| Operation | Construction |
| --- | --- |
| dual f | repMap (Op f) |
| transpose | dual f after double-negation introduction |
| doubleNegInv | index corepUniv |
| linDist | uncurryDual, precompose with associatorInv, curryDual |
| linDistInv | uncurryDual, precompose with associator, curryDual |

The two inverse laws for curryDual and uncurryDual suffice for
representability. Precomposition commutes with uncurryDual by
functoriality of tensor, hence also with its inverse. Successive moves
cancel the intervening uncurryDual/curryDual pair. Moving two factors
together or separately then agrees by the monoidal pentagon.

### CPS

In `Proarrow.Category.Instance.Cps`, the pole is C (Unit ~~> r),
canonically isomorphic to C r by evaluation at the unit and toEl.
To curry a pairing, evaluate its result at the unit before currying
in the underlying closed category. To implement applyDual, evaluate
and then use toEl. The existing dual object C (b ~~> r) is unchanged.
On removing the wrappers, the curried representation is the existing
Rep (Not r) in Monoidal.Closed.

`Examples.Duploid.Pole` compares the two representation round trips and
the transposes on all 16 binary Boolean functions, dual on the four
unary functions, evaluation and double-negation introduction on both
bits and all continuations, and both directions of distribution on all
256 ternary functions. These checks are extensional on total functions.

### Existing instances and free syntax

For an instance implementing dual, linDist and linDistInv directly,
curryDual specialises linDist to I and postcomposes with D of the
inverse right unitor. Evaluation uses linDistInv at I on D of the
right unitor. This keeps optimised instances usable. The laws check
the two representation round trips and agreement of all four
overridable operations with their constructions from the pole.
The old answer-complementing example would lose the complement when
the two representations cancel, so it fails the distribution checks.

FREE stores CurryDual and ApplyDual. Its object language still uses
DualF and UnitF. The fold interprets both operations in the target,
and the test in Props.Free checks curried evaluation in FINREL.

## Do the two free constructions coincide?

The comparison is between a category of *commands* obtained from
`DUPLOID (Pole @K)`, where K is free for Dialogue modulo its equations,
and a syntax of polarised commands modulo specified reductions and
expansions. Raw FREE trees are not themselves that quotient. There are
two gaps to close even before proving a correspondence.

### What the literature supplies

* [Mangel, Melliès and Munch-Maccagnoni, Theorems 3.7 and 8.4](https://arxiv.org/pdf/2502.13033#page=22)
  go from a dialogue chirality to a dialogue duploid and reconstruct
  a chirality using the thunkable positives and linear negatives.
  Starting from the duploid, the round trip is an equivalence. This
  does not assert preservation of a strict free presentation in the
  other direction.
* [Theorems 9.4 and 10.1](https://arxiv.org/pdf/2502.13033#page=24)
  give soundness and a syntactic dialogue duploid for the linear
  classical L-calculus. The quotient uses typed reductions **and
  expansions**. Theorem 11.1 identifies tensor-central maps with
  thunkable ones. Section 12 gives a one-sided presentation with De
  Morgan negation. These are much closer to the desired equations
  than typing rules alone. Explicit shifts and arbitrary operation
  symbols in our experiments still need a translation.
* [Melliès, Game semantics in string diagrams, Theorem 2](https://www.irif.fr/~mellies/tensorial-logic/1-game-semantics-in-string-diagrams.pdf#page=27)
  gives a game model of the free dialogue category on a category X.
  Morphisms are total innocent strategies. The factorisation is unique
  up to specified equations. This suggests comparing strategies rather
  than treating a chosen sequence of factors as canonical syntax.
* [Chaudhuri, Miller and Saurin, Canonical Sequent Proofs via Multi-Focusing](https://www.lix.polytechnique.fr/~dale/papers/tcs08trackb.pdf)
  relate maximal multifocusing to proof nets for unit-free multiplicative
  linear logic. This does not cover our units, shifts or the mixed cut
  whose two bracketings yield distinct Boolean answers.

### Why evaluation at the unit needs its own law

Write I for the tensor unit, R = D I and ρ for the right unitor.
The law `applyDual unit` in DialogueStructures requires evaluation
at I to be ρ_R. It equates the following two terms R → R even in the
absence of generating arrows.

    id
    θ = applyDual_I ∘ ρ_R⁻¹

[Comparison.hs](Duploid/Comparison.hs) folds both raw FREE terms into a
one-object countermodel. Its arrows are bits, composition and tensor are
XOR, and the structural isomorphisms are zero. Choose evaluation 1
and curry by adding 1. Uncurrying also adds 1. Thus the representation
laws hold. Dual and both distributions act identically on arrows.
Nevertheless θ denotes 1 and id denotes 0. In the ordinary untwisted
model they both denote 0. The test runs the registered law directly
against the countermodel and checks that it rejects this choice.

Without the unit law, tabulating both arrows gives distinct commands
P R → N (OP I) in the induced duploid. Indexing recovers the two original arrows.
The distinction therefore survives the passage to commands.

In fact θ is an automorphism. Its inverse is curryDual ρ_R. For every
f : A → R, uncurrying f and precomposing with ρ_A⁻¹ gives θ ∘ f by
naturality. This map is bijective, which proves both inverse equations.
There is even a normal form for the sublanguage generated by θ and
its inverse under composition. Add their signed exponents. Distinct
integers cannot be equal under the other laws, since the same model
with integer addition, evaluation +1 and currying subtracting 1
interprets θ to 1. The bit test is the finite quotient of this argument.

In the standard games, I is empty and D I is the singleton regular
game. There is only one total innocent endomorphism of that game.
After the opening move the only response is the opposite copy of
that move, with no atomic label to choose. See [the game definitions
and Proposition 1](https://www.irif.fr/~mellies/tensorial-logic/1-game-semantics-in-string-diagrams.pdf#page=13).
So an interpretation into those games cannot reflect equality for
the presentation without the unit law. This is a distinction between
presentations. It does not refute the equivalence of models or prove
that a particular System L quotient identifies these terms.

### A choice about the pole

Identifying the chosen answer object with D I at the type level did
not make its canonical comparison the identity. To remove this extra
choice, require applyDual_I = ρ_R. Equivalently require θ = id.
Given a model with evaluation e and currying c, one can normalise
the choice by setting

    e'_B = θ⁻¹ ∘ e_B
    c' f = c (θ ∘ f).

Uncurrying then postcomposes the old result with θ⁻¹. The two
corrections cancel in dual, transpose and distribution. The new
evaluation at I is ρ_R. This change preserves the curried operations
but changes the denotation of raw evaluation terms. Imposing it as
an equation is a genuine change to the strict universal property.
In the quotient by DialogueStructures, all powers of θ now equal id.
The raw FREE syntax still records how a term was built.

Why can the ordinary dialogue operations miss this? For each pair
of objects the transport from old pairings to new ones is

    T(p) = θ⁻¹ ∘ p.

It is natural because both profunctor actions precompose. Indexing
T(p) with the new representation gives the old index of p. Coindex
also agrees, since swapping the arguments precomposes. In particular
T preserves both cut operations, which use only the profunctor actions
and those two indices. It preserves the identity and shift maps by
uniqueness of the universal elements. This gives an isomorphism of
the induced duploids, fixing the objects. It takes the old evaluation
to the new one. It need not fix a raw K-arrow used as a pairing.
Consequently a translation built only from the duploid structure
cannot recover which evaluation was chosen relative to the raw
right unitor. That is precisely the extra comparison our test uses.

### A second issue even after normalising the pole

A generating arrow of X denotes a value map. An arbitrary positive
edge of our polarised quiver denotes a computation. Embedding the
latter directly as a value would make it thunkable and rule out the
flip-the-answer example above. For example, an effectful edge P A → P B
needs a generator of type A → D (D B), or equivalently a pairing
A ⊗ D B → R. This is a generator at a compound type. The theorem
for an ordinary base category X does not by itself give a normaliser
for that extended signature.

The first useful comparison is therefore the structural fragment
with just atoms, no operation symbols, and the normalised pole. Match
the L equations to the dialogue operations, then prove that reading
back an interpreted command gives the original command modulo those
equations. Soundness gives only one inclusion of equalities. Keep the
mixed-cut example as a check when reintroducing opaque operations.

## The free dialogue category on objects

Take X discrete in [Melliès, §2](https://www.irif.fr/~mellies/tensorial-logic/1-game-semantics-in-string-diagrams.pdf#page=9)
and [Theorem 2](https://www.irif.fr/~mellies/tensorial-logic/1-game-semantics-in-string-diagrams.pdf#page=27).
The only possible colour on an atomic response is an identity.
We still need to distinguish occurrences of the same atom, for instance
to distinguish identity from symmetry on A ⊗ A.

A possible representation of objects is

```haskell
type Forest a = [Tree a]
data Tree a = Atom a | Regular (Forest a)
```

Unit is the empty forest, tensor concatenates forests, and D wraps
a forest in a single Regular node. Thus R = D Unit is a regular leaf.
Index moves by their paths. Roots are Opponent moves and polarity
alternates with depth. For a map A → B take the disjoint union of the
two forests and reverse polarities on A. There is no new root for
the arrow.

A play starts on B. Each move occurs at most once, after its parent.
Each Opponent move gets a Player response of the same kind (regular
or the same atom). A strategy includes the empty play and all even
prefixes, with deterministic responses. Every maximal play must use
all moves. Innocence makes the response depend only on the Player
view. To compute it on a history ending in a question, repeatedly
erase earlier whole rounds neither of whose moves parents a remaining
later move. For a small reference implementation we can compare sets
of even plays directly, avoiding a separate proof about compressing
them into views. Composition interacts on the common forest and hides
its moves.

### Currying preserves the play

In A ⊗ B → R the first move must be the sole output move. In
A → D B it must be the new root. After that move the same A and B
moves are enabled with the same polarities and internal dependencies.
The only new parent edges go from that first move to the B roots.
Hence curryDual just readdresses moves. In particular applyDual is
copycat on D B under the inverse readdressing. When B is empty this
leaves precisely the right unitor on R.

### A test with no atoms at all

Write S = D (D R). Both sides of S → S are chains of three regular
moves. Number source moves s1,s2,s3 and target moves t1,t2,t3 from
the root. The complete alternating plays are exactly

```
t1 s1  s2 t2  t3 s3    id
t1 t2  t3 s1  s2 s3    doubleNegInv @k @R . tripleNeg @(Unit :: k)
```

After t1 the first response chooses the row. In the first row,
responding to s2 with s3 would leave only a Player move enabled.
All other continuations are forced. Each row with its even prefixes
is a total innocent strategy. The second row runs the target part of
double-negation introduction before asking the source for R, then
finishes triple-negation elimination there. In the opposite composite
R → S → R the only possible play is copycat. Thus we get a proper
retract even in the fragment generated by the unit alone.

This supplies an equality test for the structural dialogue fragment
assuming the dialogue equations of the theorem. To apply it to our
L syntax we still need the comparison with those equations and a
readback argument. In particular the theorem does not prove that the
tested Laws list presents exactly that quotient.

### Executable reference model

[Games.hs](Duploid/Games.hs) folds FREE syntax with no generating
arrows into strategies. Use EMB on Symbol labels for generating objects.
Each structural generator can respond using only the address of the
last Opponent move. Tensor and currying reindex these addresses.
Composition passes a response on the hidden interface to the other
strategy until a response reaches the external boundary. This preserves
history independence for these terms. We need no assumption about
arbitrary innocent strategies to implement this fold.

The tests compare maximal plays in a fixed traversal order. The
enumerator checks enabling, alternation, colour matching and exhaustion
of the forest on every branch. It is intended for small examples since
independent components can produce factorially many interleavings.

### Wiring as a normal form

Fix the two endpoint forests. List the Opponent moves in preorder,
source before target, and record the address of each response. This
is the entire content of `Wiring`. The two addresses of a round need
not lie on opposite sides of the arrow.

For the total history-independent strategies above, equal tables give
equal plays by induction on rounds. The position determines which
Opponent moves are enabled and the table determines each response.
Conversely, choose any maximal play. Finiteness ensures one exists,
and totality means it contains every move exactly once. Its consecutive
pairs therefore recover the whole table, even when both forests are
empty. Thus equal plays imply equal tables. This uses totality in an
essential way. We never compare answers at unreachable questions.

The fold computes the table directly by asking the strategy once per
Opponent address. This is a count of queries, not a bound on the cost
of following a response through a composite. For example, copycat on
sixteen independent atoms has 16! complete plays and sixteen entries.

#### Recognising legal tables

First require a colour-preserving bijection from Opponent to Player
moves, treating regular moves as a separate colour. This is necessary
by the same complete-play argument. Identify each round by its
Opponent move o and write w(o) for the reply.

1. If o has a parent p, it is a Player move. The unique round
   replying with p must precede o. Draw an edge from that round to o.
   Require this graph to be acyclic.
2. If w(o) has a parent q, it is an Opponent move. Require q to be
   o itself or an ancestor of o in the graph from step 1.

A cycle would prevent any complete play. For necessity of step 2,
Opponent can choose the path from a root to o without visiting any
other branch. Each previous response enables the next question.
If q is missing from this path the reply would be illegal.

Conversely, after any number of rounds the completed rounds are
ancestor-closed. Any enabled question has all its ancestors present,
so its reply is enabled by step 2, fresh by bijectivity and correctly
coloured. Whenever rounds remain, a minimal remaining round is
enabled. Thus all maximal plays are complete and their round orders
are exactly the linear extensions of the forest from step 1.
History independence gives innocence immediately.

`valid` checks the two conditions in one traversal from the roots.
The tests compare it with exhaustive play exploration for every
bijection between Opponent and Player moves on every pair of ordered
regular forests with at most six moves combined, plus labelled cases.
This establishes a normal form for the interpreted strategies. It
does not yet give a syntactic readback into our polarised calculus.

### Reading a wiring back into FREE

`readback @a @b` in [Games.hs](Duploid/Games.hs) accepts a validated
wiring and reconstructs a typed arrow from a to b. It returns Nothing
on invalid tables. The endpoint witnesses cover Unit, tensor, Dual and
EMB of a symbol-labelled atom. They retain the original parentheses
and units. Occurrences keep their original addresses during recursion.

The invariant for a subproblem Γ → B is that the roots of B are the
current questions. The roots of Γ are exactly the available inputs
whose unique uses lie in the remaining round forest. Initially these
are the source roots. The ancestry condition on replies means that
any further input becomes available in the scope where it is used.

* For B₁ ⊗ B₂, split Γ by membership of each input's use in the
  subforest of B₁. Each use belongs to exactly one side. Tensor the
  recursive results after the corresponding permutation of Γ.
* For D Z, let m be its root. The inputs immediately available after
  m are Γ and Z. The answer w(m) is regular, so its occurrence has
  type D T for some T. Select it with a symmetry and reassociation
  σ taking Γ ⊗ Z to D T ⊗ Δ. The children of w(m) are precisely
  the new questions, with forest T. Recursively build f from Δ to T.
  The result is

  ```haskell
  curryDual (applyDual . (id ** f) . σ)
  ```

  For example, on D A → D A the first reply selects the input
  consumer. Its argument is the newly bound A, so the recursive
  arrow is identity. A reply can also select a consumer in Z itself.
* An atomic question has an atomic reply of the same colour and no
  subrounds. Its only input is that atom. The empty target consumes
  no inputs. Both cases reduce to identities after removing units.

Each negation step consumes a round. A tensor step splits the remaining
rounds and reduces the target syntax size on any branch retaining all
rounds. This gives termination by lexicographic induction. In the
negation step evaluation answers m with exactly the selected input,
then routes its argument questions to f. Currying preserves those
pairs. The tensor step simply reunites the two disjoint tables with
their original addresses. Thus induction gives
`normalForm <$> readback @a @b w == Just w` for every valid w.

The bounded tests compare acceptance against independent play
exploration and compare both the reconstructed table and the maximal
plays. A separate sixteen-root example checks readback without play
enumeration. This proves representability of valid tables by structural
terms. The [correctness proof](#correctness-of-the-focused-normal-form)
below establishes the converse for the structural fragment.

### Focused commands and the two binders

Readback factors through `focus` in [Games.hs](Duploid/Games.hs) and
`denote` in [Typed.hs](Duploid/Typed.hs).
Here is the one-sided syntax with context permutations implicit.

    v ::= x | () | (v, v) | μ̃ x. c
    c ::= ⟨v | k⟩

In a command k is a consumer occurrence in scope. The wiring picks k
and the subrounds determine its argument v. Binding a tensor input
brings its components into scope together. A Split witness assigns each
input port to one of two subcontexts, preserving order in each.
Selecting the head is the special case where the first subcontext
is one consumer.

Write R = D I. A body with context X ⊗ A denotes X ⊗ A → R.
Binding its A input gives a consumer X → D A by currying. To expose
a positive A *output*, the body instead has context X ⊗ D A. The
occurrence being bound is now a continuation α. Hence

    μ α. c    at P X → P A
    μ̃ α. c   at X → D (D A)

are two readings of the same body in the induced duploid. The first
packages the pairing in Duploid, the second takes its index. We cannot
infer which interface the author intended from the wiring alone.
This explains why the focused syntax has a single binder constructor
and a separate μ interpretation at the positive interface.

The two cuts can be calculated directly on these pairings.

* Through P A, given f on X ⊗ D A and g on A ⊗ B, bind the A in g
  and substitute that consumer for the continuation in f. The result
  is f ∘ (id ⊗ curryDual (g ∘ swap)). This is precisely • because
  coindex of the second pairing curries after exchange.
* Through N (OP A), given f on X ⊗ A and g on D A ⊗ B, bind the A
  in f and substitute that consumer in g. This gives
  g ∘ (curryDual f ⊗ id), precisely ◦ by index of the first pairing.

The tests recover the bodies from wirings before taking either cut.
For a further positive test take a pending computation m : D (D A)
and f = μ α. ⟨m | α⟩. Following it with a lifted exchange s on two
identical atoms sends m to D (D s) m. The resulting wiring differs
from copycat even though the two atoms have the same label.

These equations interpret substitution by composition in FREE.
The next section gives a syntactic algorithm on focused trees. The
comparison with the full two-sided language, including arbitrary
cuts between binders and explicit shifts, remains open.

### Intrinsically typed normal forms

[Typed.hs](Duploid/Typed.hs) indexes each value by its entire linear
context and result, and each command by its entire context. For an
atomic A, the η-long identity on D A is

    MuTilde Bound (Branch L R SkipR SkipL) (Variable L)
        :: Value (Dual A) (Dual A)

The binder extends the context D A with A. Branch sends the consumer
left and the bound atom right. SkipR drops the empty right child of
the first output, SkipL the empty left child of the second. Variable L
consumes the remaining atom. The empty binder works the same way.

    MuTilde Bound (Branch L Zero SkipR SkipL) (Trivial Zero)
        :: Value (Dual Unit) (Dual Unit)

Split works on the existing tensor trees. Its flattened description
is a list of L and R choices, one per atom or consumer. A consumer is
opaque regardless of its argument block. Unit contributes Zero and
no choice. Branch combines the two child splits by pruning empty
subtrees independently on the two sides. Merge is forced by the
result types of the children. SkipL handles an empty left child,
including two empty children. SkipR requires a nonempty left child
and an empty right child. Keep requires both children nonempty.

Consequently, for a fixed input tree and assignment of occurrences
there is exactly one witness, by induction on the tree. Equal types
can still admit different assignments, as required for exchange.
A variable uses `Split x (EMB s) Unit` to select its one atom.
There is no composition of routing proofs in the syntax. Interpretation
builds the corresponding symmetry and unitors in the target category.

### Generators as typed heads

Every Term constructor carries exactly one Split. The consumer
constructor includes the head and its argument directly. Omitting
object constraints, the relevant declarations are

    data Head sig h b where
      Bound :: Head sig (Dual b) b
      Named :: sig b -> Head sig Unit b

    MuTilde :: Head sig h b -> Split (x ** a) h r
            -> Term sig r b -> Term sig x (Dual a)

    type Body sig x = Term sig x (Dual Unit)

Bound selects a consumer in scope, either free or introduced by a
binder. Named takes no port, leaving all ports for its argument.
The signature index fixes the argument type. Each occurrence checks
its own argument. Erasure recovers the layout of the bound block
from the right child of the split. No port layout is stored in Term.

Value and Command specialise Term and Body to the empty signature
NoOp. Exposing a binder on `a` moves `a` into the context and appends
an empty block to the split. Abstracting it removes that block.

    expose   :: Term sig x (Dual a) -> Body sig (x ** a)
    abstract :: (Ob x, Ob a) => Body sig (x ** a) -> Term sig x (Dual a)

Games.typed reads a structural arrow into Value. Generated.normal
first reads the open structural body, then substitutes a closed symbol
for each operation parameter. Sub.closedLeft does this without adding
an empty factor to the data context. At the selected head this changes
Bound to Named. Normal sig a b is an alias for the NF arrow
from Fm a to Fm b over Operation sig. Operation wraps a symbol
with the shape evidence
needed to reopen it. Generated.reopen allocates fresh slots by walking
the actual calls. Only Open retains a slot tree. The Maybe on normal
comes from decoding the game wiring.

Generated.equal takes a signature-specific matcher that supplies a
type equality when two symbols agree. It compares normal forms
directly. Matching the choices of a Split recovers equality of its
two hidden subcontexts because each Merge is forced. The argument
types of two Bound heads then agree by the selected consumer, and
those of two Named heads agree by the symbol matcher. In particular
swapping two equal-typed input wires is observable, while renumbering
slots together with their symbols has no effect. Generated.forget
still provides a projection to the independently tested erased syntax.

### Regrouping contexts without type-level append

The first structural case of typed substitution is a change of
partition. Suppose a tuple on X has two branches using L and R.
A subsequent split asks each of these branches for two pieces.
The result must interleave the pieces in their original X order.
For example, if L uses positions 0 and 2, and R uses 1 and 3,
taking all of both branches on the left must recover 0,1,2,3.

    regroup :: Split x l r -> Split l a b -> Split r c d
            -> Regroup x a b c d

    Regroup :: (Ob u, Ob v)
            => Split x u v -> Split u a c -> Split v b d
            -> Regroup x a b c d

The new intermediate contexts u and v are existential. They need no
formula in terms of a,b,c,d, since the four types alone do not record
the original interleaving. At each Branch, unmerge pulls the requests
through the earlier pruning decisions. Recurse on the two original
subtrees, then combine the results, pruning empty branches again.
At a leaf the two choices simply trade places.

Typed.interchange uses these witnesses to substitute a tuple into
swapInner. It keeps all four subterms intact, including their binders.
Games checks both the intermediate order and the final four blocks
on all 256 row and column assignments of four identical atoms with
empty factors. The next section uses the same regrouping operation to
substitute for a consumer head.

### Typed hereditary substitution

[Substitution.hs](Duploid/Substitution.hs) implements composition and
application directly on the intrinsic syntax.

    compose :: Ob x => Term sig x y -> Term sig y a -> Term sig x a
    send    :: (Ob x, Ob y) => Term sig x (Dual a) -> Term sig y a -> Body sig (x ** y)

Sub t x y supplies ports of y using exactly the context x. Here t is
`Term sig`. The additive forms use the same machinery with `Val sig`.
Same leaves a whole block untouched. Nil and Atom carry their usage
witnesses.
Closure holds the consumer term including its binder.
Pair combines two substitutions with a polymorphic operation Divide.
Given a split requested from each child, Divide regroups the four
pieces into the two requested results. Two implementations suffice.

* Under a binder, adjacent combines the old substitution with Same
  on the freshly bound block. This retains the actual tensor boundary.
* For a tuple or a cut, regroup uses the stored split so that the
  captured ports and the argument ports can interleave.

The central operation is

    pull :: Sub t x y -> Split y a b -> Divided t x a b

The result contains a split of x and two substitutions with targets
a and b. A closure goes entirely to the side requesting it. To prune
empty factors from its captured context, trim adjusts the first
subsplit of its body and leaves the bound block untouched. At a pair,
pull both requests through the corresponding substitutions and apply
Divide. When a requested side was pruned away by Merge, the Clean
witness proves that its input is also empty. A closure with *no*
captures can still supply a nonempty consumer port, so the converse
would be false.

For a call, pull back the selection of its head. If the head is
unchanged, rebuild the call with the substituted argument. If it is
a closure, enter its body with the captured ports unchanged and the
argument supplied at the bound block. A second closure can now be
exposed. A standalone send appends the trailing unit only after
the last head reduction. For example,

    (λk.k(x)) (λy.h(y))  →  (λy.h(y))(x)  →  h(x).

This example is built directly from the GADTs in Games. At the final
boundary A ⊗ D A for atomic A, GHC accepts the single pattern for
h(x) as exhaustive.

The split operations recurse on finite trees. Between head reductions
substitution descends through the syntax. Each head reduction consumes
a binder and a call without duplicating any supplied argument, giving
the same termination measure as the erased calculus. GHC checks the
indices and pattern coverage. Termination is a mathematical argument.
The implementation requires neither a type-level append nor a dynamic
arity check. The tests compare the result with game interaction and
the erased algorithms on the same 6,774 bounded composites.

The NF category uses typed composition. At a Named head,
substitution recurses through the arguments and keeps the operation
head fixed. Tests compare composing two normal forms with normalising
the open composite, including nested and repeated operations. They
also check direct typed equality after reopening, a hand-built closed
nullary call, and graphs that differ only by their operation symbols.

### A dialogue category of normal forms

[Normal.hs](Duploid/Normal.hs) gives Forms sig the objects of the
dialogue fragment. An arrow NF (Fm x) (Fm y) carries a Term sig x y.
The Form dictionary supplies the η-long identity. Composition is
hereditary substitution.

Tensor first prunes the source of each premise. On a closure this
changes only the free part of the split, leaving the bound block
untouched. The two pruning witnesses give the split for Together.
Exchange flips this split. The associators use the same witnesses
to group two adjacent premises under an inner Together.

Currying takes a command on x ⊗ a, represented by a consumer of I.
Its body has context (x ⊗ a) ⊗ I. Removing the trailing empty block
leaves exactly the context x ⊗ a required to bind a. Evaluation sends
the η-expanded argument to the selected consumer. A generator uses
a Named head. All these operations construct typed forms
directly.

The standard category, monoidal, symmetry and dialogue tests use
Forms (Operation Sig). Game search supplies structural premises and
premises with one operation parameter. The laws compare typed terms
with Generated.equal. A separate check compares direct commands and
a nested pair of calls with normalisation through Open.

### The induced duploid on typed bodies

In [Normal.hs](Duploid/Normal.hs), `Polar sig` abbreviates
`DUPLOID (Pole @(Forms sig))`. The two endpoints determine the
context of one command. Writing D for Dual, the four cases are

| Source | Target | Boundary |
| --- | --- | --- |
| Positive A | Positive B | A ⊗ D B |
| Positive A | Negative B | A ⊗ B |
| Negative A | Positive B | D A ⊗ D B |
| Negative A | Negative B | D A ⊗ B |

The pole stores a term returning D I. Its outer MuTilde binds no
ports. The functions `body` and `bind` just unwrap and wrap the
category constructors. Both use the same term of type
`Body sig (Boundary x y)`. A symbol indexed by that block gives
an arrow from x to y via `generator`.

The existing duploid instance supplies both cuts. Cutting through a
positive object substitutes a continuation into the first command.
Cutting through a negative object substitutes a value into the second.
Both use hereditary substitution in Forms. The tests exercise the
three permitted reassociations and the four shift equations. For
the remaining mixed case, a producer F, a pairing command and a
consumer J give distinct bodies. Each agrees with game readback of
the corresponding parenthesised Open expression.

### Interpreting normal forms directly

[Fold.hs](Duploid/Fold.hs) takes an interpretation f of the atomic
colours in a Dialogue category K. Write ⟦A⟧ for Lower f A. An
Assignment supplies one arrow ⟦A⟧ → D I for each symbol on A.

    term     : Term sig X A → (⟦X⟧ → ⟦A⟧)
    command  : Body sig X   → (⟦X⟧ → D I)

Each Split denotes a structural arrow. A Branch tensors the two
child arrows, exchanges the middle factors, then applies the two
merges. SkipL and SkipR interpret as unitors and Keep as identity.
Together follows this routing by the tensor of the two premises.
MuTilde curries the call. A Bound head evaluates the selected consumer
on the interpreted arguments. A Named head removes the empty left factor
and applies the assigned arrow to the arguments.

These clauses explain why the extension is forced for a strict
Dialogue interpretation. Each clause expresses the constructor
using preserved operations and the given generators. To check
composition, the key equation is

    ⟦Sub.compose v w⟧ = ⟦w⟧ ∘ ⟦v⟧.

The substitution argument proceeds simultaneously for terms and
bodies. Pulling a partition through a pair routes each occurrence
to the same premise on both sides by symmetric monoidal coherence.
Under MuTilde use naturality of currying in the free context. When a
Bound head becomes a closure, evaluation cancels currying
and the remaining cut is the smaller substitution into its body.
An opaque head just composes its assigned arrow with the argument
interpretation. This is the semantic counterpart of the termination
argument above.

Fold.At preserves polarity and interprets the underlying object.
Since Lower preserves Dual, it commutes with both Pos and Neg.
Fold.cut therefore interprets the body directly as a pole in K.
The two cuts use the two transposes of that pole, so preservation
of currying and exchange gives preservation of both cuts. The
shift maps use the corresponding universal arrows.

Generated.foldTests checks self-interpretation, substitution of a
compound command for F, and agreement with the open interpretation
in CPS Bool. These are finite checks of the strict extension. The
argument above is informal and assumes the target Dialogue laws.

### Hereditary substitution on focused terms

[Hereditary.hs](Duploid/Hereditary.hs) implements the substitution
step directly. The projection `terms` numbers the input ports in order
and runs the stable splits on that environment. Tensor becomes concatenation,
Unit the empty list. Under a binder, Left i names its ith input and
Right x names an outer variable. Recursing under a binder lifts each
inserted term with Right on its free variables. Hence equality of the
resulting terms ignores the original names.

The key operation is `send`. If the head is still a variable, keep
the command. If the head has become a binder, immediately substitute
its arguments into the body. For example,

    (μ̃ k. k x) (μ̃ y. h y)
      → (μ̃ y. h y) x
      → h x

The second application is a new cut exposed by the first substitution.
For linear inputs each reduction consumes a binder and its application
without copying any argument. Between reductions substitution descends
through a finite tree. This explains termination on the intended domain.
The erased datatype itself enforces neither typing nor linearity.
Missing slots and arity mismatches can return Nothing.

The negative cut is ordinary composition with a singleton list of
consumers. For the positive cut, given f : X → D (D A) and
g : A → D B, work under a fresh B binder. Exchange the A and B
variables in the body of g to obtain a consumer of A, then send it
to f. All these operations use syntax alone.

The tests compare the results with focused readback after interaction
and hiding for all 6,774 composable pairs on regular forests of at most
four moves per endpoint, plus examples with repeated atoms. Positive
cuts are checked separately against the pairing calculation, including
a pending computation and an empty argument. These comparisons start
with already focused terms. The next comparison starts with FREE arrows.

### A direct Dialogue instance for focused terms

[Focused.hs](Duploid/Focused.hs) exports `direct`, a second fold of
the structural FREE syntax. Both folds start from the discrete category
of Symbol labels with an empty arrow signature. They share the input
syntax and the datatype used to compare results.

    FREE ── fold into Focused ────────────────────→ [Term Int]
      └── fold into games → wiring → focus → erase ↗

The top path does no game interpretation or readback. Its recursive
operation on types is η-expansion. An atom expands to its variable,
Unit to the empty list and tensor to concatenation, numbering the
second block after the first. A variable k of type D A expands to

    μ̃ x. ⟨expand_A(x) | k⟩

where x is the block of inputs for A. This is the identity at D A.
The recursive expansion matters when x itself contains a consumer.
The identity at D (D A), for atomic A, reads

    μ̃ k. ⟨μ̃ x. ⟨x | k⟩ | m⟩

Here m is the free input and k is bound one level outside x. This
differs from double-negation introduction on an input a, which reads
μ̃ k. ⟨a | k⟩.

Composition is hereditary substitution. Tensor shifts the free slots
of its second operand by the input width of the first. Symmetry
expands the two blocks in reverse order. Parentheses and explicit
units disappear when numbering slots.

Since R = D I, a pairing is a command under a zero-input binder.
Evaluation calls the first slot with the expansion of the remaining
slots. Currying X ⊗ A → R keeps the command and binds the final A
block. The earlier X slots stay free. Renaming under nested binders
uses the Functor instance of Term, preserving their local slots.
Thus currying evaluation yields exactly the expansion above.

The two outputs are compared at fixed endpoints, since erased terms
alone do not record atomic types. The tests include hand-written
expected terms, the bounded composition comparison, both duploid
cuts and the proper retract. The proof below explains why
the hidden Focused constructor can rely on the fold to maintain slot,
arity and linearity invariants.

## Correctness of the focused normal form

**Claim.** For parallel structural terms f and g in `Focused.Syntax`,

    direct f = direct g    iff    f ≡ g.

Here equality on the left is literal equality of lists of scoped terms.
On the right use the least typed congruence generated by the category,
monoidal, symmetric monoidal and dialogue equations together. Each law
is an equation schema, closed under arbitrary well-typed instances and
both directions. The relevant lists are [CategoryOf](../../src/Proarrow/Tools/Laws.hs),
[Monoidal and SymMonoidalStructures](../../src/Proarrow/Category/Monoidal.hs)
and [DialogueStructures](../../src/Proarrow/Category/Monoidal/Dialogue.hs).
The last list alone does not include its superclass laws. The claim is
about this congruence, independently of any bounded rewrite procedure.

The signature has object symbols, I, tensor and D. There are no arrow
symbols. We reason about finite, well-typed structural expressions.
The proof below is mathematical. It does not depend on completeness
of the game interpretation or on the bounded enumeration.

### 1. Recovering the equations used in the proof

LawBody has six independent object parameters. Tensor interchange
applies to any two composable pairs f, g and h, i, with types
A → B → C and D → E → F.

    (g ⊗ i) ∘ (f ⊗ h) ≡ (g ∘ f) ⊗ (i ∘ h)

Associator and inverse associator naturality apply to arbitrary
f : A → B, g : C → D and h : E → F. These are the full equations
used below to move substitutions through tensor and reassociation.

The separate FREE constructor `one` also needs accounting for. Put
u = one at I. Unitor naturality at id gives u ⊗ id ≡ id and
id ⊗ u ≡ id by cancellation. Therefore u ⊗ u ≡ id by interchange.
Right unitor naturality at u gives ρ ∘ (u ⊗ u) ≡ u ∘ ρ, hence u ≡ id.
We can now use [symmetric monoidal coherence, Mac Lane XI.1](https://math.mit.edu/~hrm/palestine/maclane-categories.pdf#page=260).
A structural shuffle is determined by the permutation of occurrences,
including when several occurrences have the same object. We suppress
those shuffles below. The same convention applies inside each D by
using the given object at that boundary, without identifying distinct
object expressions.

Write R = D I, e_A = applyDual, C_A = curryDual and
U_A(q) = e_A ∘ (q ⊗ id_A). The two inverse laws give U C = id and
C U = id. In particular

    U_A(q ∘ h) ≡ U_A(q) ∘ (h ⊗ id_A)
    C_A(p ∘ (h ⊗ id_A)) ≡ C_A(p) ∘ h.

The first line is interchange. Apply U to both sides of the second
and cancel using the first. Finally e_I ≡ ρ_R gives U_I(q) ≡ q ∘ ρ
and C_I(p ∘ ρ) ≡ p. Thus packaging a command in an empty binder
has no residual effect. The other Dialogue laws are definitions of
derived operations. Expand those before the proof.

### 2. A calculus for the intermediate reductions

Flatten outer tensors to lists and I to the empty list. A slot has
atomic type or type D A, with A retaining its own block structure.
Keep the original endpoints for inserting and removing the canonical
parentheses and units. Write λ here for the one-sided μ̃ binder.

* A value of atomic type is a variable of that type. A value at D A
  is λx.c, binding the block x of type A in command c.
* A tuple of values supplies an output block. Contexts are split
  linearly, so each input is used once across the tuple.
* A command is k(v), where k is a consumer variable of type D A
  and v supplies A. During substitution also allow (λx.c)(v).

Names are up to α-conversion. Free slots are fixed by the ordered
input. The nested Either representation records binder depth and
position, so it selects a unique naming. There are no type annotations
to guess when reading a normal tuple at fixed endpoints. The output
determines each bound block, and a head slot determines its arguments.

Use the single compatible reduction

    (λx.c)(v)  →  c[v/x].

Block substitution preserves typing and linear usage. Every step
removes a binder and an application, with each argument inserted
exactly once. Hence reductions terminate. Disjoint redexes commute.
For nested redexes, a step inside an argument has exactly one residual
after substitution. A step inside the body commutes with the outer
step by capture-free substitution, renaming its inner binder fresh.
These exhaust the overlaps. Termination and local confluence give a
unique normal tuple, written nf. In particular reducing a subterm
before any further substitution yields the same final nf.

This also describes the implementation. `subst` lifts an environment
under λ, fixing the newly bound variables. `substitute` substitutes in
the arguments and head. `send` keeps a variable head or contracts an
exposed redex and continues. Thus it performs a reduction sequence
ending in normal syntax. Its lookup and arity failures are impossible
on the typed linear fragment by preservation.

### 3. Equal arrows have equal focused terms

Let E_A(x) expand a block of variables. Take it componentwise for a
tensor, empty at I, the variable at an atom, and at a consumer take

    E_{D A}(k) = λx. k(E_A(x)).

Two identity properties follow together by induction on types.

1. Replacing a block x by E_A(x) in a normal expression preserves its
   normal form.
2. Substituting any normal tuple v for x in E_A(x) normalises to v.

For an atom these are variable substitution. Tensor splits and I has
no occurrences. In the first property a consumer k occurs as a head
k(w). Substitution creates (λx.k(E_A(x)))(w), which reduces to k(w)
by property 2 for A. In the second, substituting λy.c for k gives
λx.(λy.c)(E_A(x)), which reduces to λx.c[x/y] by property 1 for A.

Take normal tuples as arrows, with composition by substitution and
nf. The identity properties are the two unit laws. Associativity
follows from associativity of capture-free simultaneous substitution
with disjoint contexts and the ability to delay nf until the end.
Tensor concatenates tuples on disjoint inputs. The two substitutions
on disjoint blocks commute, giving interchange. Structural maps are
expansions of permuted input lists. Substitution of those lists only
renames slots by the identity properties. Hence the naturality squares
act by the same relabelling on both sides, and the triangle, pentagon,
inverses and hexagon act by the same permutations.

A map into R is a singleton λ().c. Currying X ⊗ A → R changes it to
λx.c with the final A block bound. Evaluation on (k,x) is
λ().k(E_A(x)). Consequently uncurrying a map λy.c gives

    λ().(λy.c)(E_A(x))  →*  λ().c[x/y].

This reopens exactly the bound block, proving both inverse laws.
At I, evaluation is λ().k(), the expansion of k : R, as required
by the right unitor law. All other dialogue operations use their
definitions. This verifies the laws in the focused model and matches
the clauses of [Focused.hs](Focused.hs). The fold therefore respects
the generated congruence, proving f ≡ g implies direct f = direct g.

### 4. Equal focused terms give a derivation of equality

Interpret the intermediate syntax back in the quotient of FREE.
Denote an atomic variable by its identity and a tuple by tensoring
its components after the shuffle that groups their inputs. Denote
a consumer variable in head position by its identity, a binder by
C of the body and a command h(v) by e_A ∘ (⟦h⟧ ⊗ ⟦v⟧), with the
appropriate input shuffle. Commands have target R. For an empty
tuple use the unit identity. Coherence makes this independent of
the chosen decomposition of shuffles.

For any simultaneous linear substitution σ, including before nf,

    ⟦t[σ]⟧ ≡ ⟦t⟧ ∘ ⟦σ⟧.

Here ⟦σ⟧ supplies the tuple of replacements in context order, with
identities for untouched slots. For a variable this is the identity
law. In a tuple, naturality of the input shuffle groups the replacements
by component and interchange applies the induction hypotheses. The
command case has the same split between head and arguments, followed
by evaluation. For a binder the lifted substitution is σ ⊗ id, so
the result follows by the C naturality equation in section 1.

A redex with body interpretation p and argument interpretation v
therefore satisfies

    e_A ∘ (C_A(p) ⊗ v)
      ≡ U_A(C_A(p)) ∘ (id ⊗ v)
      ≡ p ∘ (id ⊗ v)
      ≡ ⟦c[v/x]⟧.

Thus nf preserves the interpretation. Also ⟦E_A⟧ ≡ id by induction.
The consumer case is C_A(e_A ∘ (id ⊗ id)) ≡ id by C U. Hence a
permuted expansion denotes the corresponding structural isomorphism.

Now induct over a FREE expression f to obtain ⟦direct f⟧ ≡ f.

* Identities, unitors, associators, symmetry and one use the expansion
  result and section 1. Tensor uses the definition on tuples.
* Composition uses the substitution lemma and preservation by nf.
* Direct evaluation packages the evaluation command with expanded
  arguments in an empty binder. Expansion denotes identity and
  C_I(p ∘ ρ) ≡ p removes the packaging, leaving e_A.
* For currying, the premise normalises to λ().c. Its interpretation
  is ⟦c⟧ by the same empty-binder equation. Binding the final block
  instead gives C_A(⟦c⟧), exactly the desired curry.
* There is no generator case because NoArrows has no constructors.

Consequently direct f = direct g gives f ≡ ⟦direct f⟧ =
⟦direct g⟧ ≡ g. This finishes the other direction without a
faithfulness assumption on games. The proof concerns the structural
one-sided fragment. It makes no claim that arbitrary two-sided
commands, opaque effects or extra shifts admit the same quotient.

### 5. Why the game fold computes the same normal form

There is a short way to connect this proof back to the wiring model.
Temporarily allow **all** colour-preserving bijections from Opponent
to Player on an arrow boundary. We will recover the ancestry condition
for every interpreted term at the end.

Compose by gluing corresponding occurrences on the hidden interface.
Every glued vertex has exactly one incoming and one outgoing edge.
An external input therefore follows a finite path to an external
output. A path entering a cycle would give a vertex two predecessors.
Reversing paths gives the inverse bijection. Isolated internal cycles
are discarded. Gluing three diagrams and following external paths
gives the same answer in either order. This proves associativity and
justifies the recursion in the composition of `Play` responses.

Copycat is identity. Disjoint union and permutations of blocks satisfy
the symmetric monoidal equations by path tracing. There is a literal
bijection of boundary occurrences between X ⊗ A → R and X → D A.
The R root becomes the D root and the A block becomes its children,
preserving polarity and colour. Evaluation is copycat transported
back across this identification. Composing q ⊗ id with evaluation
extends each boundary path of q by the corresponding copycat wires,
so U performs exactly the inverse readdressing. When A is empty
evaluation is the right unitor. Thus every equation used in the proof
holds for these bijections. In particular the wiring of f equals the
wiring of ⟦direct f⟧ by section 4.

It remains to read a normal tuple t back from the wiring of ⟦t⟧.
Induct over its syntax, keeping distinct input occurrences throughout.

* At an atomic output the wire ends at its sole variable. At the empty
  output there are no inputs or wires.
* Tensor places the two matchings side by side after the input
  permutation. The two sets of used inputs are disjoint by linearity.
* At λx.k(v) the new root is paired with k. Its round enables exactly
  the argument questions of k, whose responses come from v by induction.
  Each occurrence of x is used in this round or in the argument
  subforest, so its parent is in scope. All other input roots were
  already available. Attaching the argument forest beneath this one
  new round preserves acyclicity and the ancestor condition.

Thus the table is valid. These are precisely the choices made by
`focus`. In the tensor case each variable is used once, so membership
in a response subtree recovers the original split. In the binder case
the first response recovers the head and the children recover the
argument tuple. Slot numbering removes any difference in names.
Consequently `syntax f = Just (direct f)` at fixed endpoints, and
equality of wirings, equality of focused tuples and equality in the
structural quotient coincide. This last argument only needs the
history-independent strategies constructed here.

## Multiplicative IsoMix

This section describes the single-row fragment. The same evaluator
handles [binary sums](Duploid/AdditiveIsoMix.md#application-and-factoring-for-binary-sums)
by factoring the calls common to all alternatives. With zero, [a separate finite quotient](Duploid/AdditiveIsoMix.md#a-finite-decision-procedure-with-zero)
accounts for commands hidden by empty tables. Both fragments now use
the same [intrinsic representation](Duploid/AdditiveIsoMix.md#intrinsic-isomix-arrows)
in the typed experiment.

[IsoMix.hs](Duploid/IsoMix.hs) experiments with the free symmetric
monoidal dialogue category on objects with a chosen isomorphism
ε : D I → I. It leaves the plain dialogue normaliser unchanged.
We can now use ε after evaluation and ε⁻¹ before currying. Thus we
work directly with the bijection

    K(X ⊗ A, I) ≅ K(X, D A).

Write C for this currying operation. We need neither a general
internal hom nor an inverse to double-negation introduction.

### What disappears

Remove I from tensors recursively. Whenever a block A reduces to
the empty block, D A reduces to the empty block too, by applying D
to the block isomorphism and using ε. This includes D (D I).
In particular there is no special port for the answer type.

A computation X → I still has to account for X. Its **output tuple**
is empty. It can have any number of independent calls. For example,
tensor two evaluations D A ⊗ A → I and compose with the unitor.
Swapping the two complete input blocks preserves this arrow by
naturality of symmetry and coherence at I. Each evaluation survives.
More generally tensoring calls and contracting the units gives
an unordered family after transporting along the input shuffle.
Repeated scalar generators I → I retain multiplicity.

### Where a call belongs

For p : X → I and q : Y ⊗ A → I we have, up to associators,

    C(λ_I ∘ (p ⊗ q)) = λ_{D A} ∘ (p ⊗ C(q)).

Here λ is the left unitor. Both sides are C(q) precomposed with
λ_Y ∘ (p ⊗ id_Y), by naturality of currying in the context. So a
call independent of a binder can always move outside it. Similarly
a call beside an argument moves outside the enclosing evaluation by
interchange and naturality of the unitor.

This suggests the following candidate normal form at fixed endpoints.

    result   = ordered tuple of values, multiset of calls
    value    = atomic wire | λblock. multiset of calls
    call     = head applied to an ordered tuple of values

Each port occurs exactly once. A binder introduces a nonempty block.
Every call immediately inside it uses at least one of its ports,
possibly deep in a nested argument. Opening a binder over several
ports can therefore expose several independent calls. Commands are
the empty-tuple case of results. An individual call still has a head.

### Two orders that really differ

Take h : D³ A and k : D² A. Both expressions below are structural
arrows D³ A ⊗ D² A → I.

    h(k)
    k(λx. h(λy. y(x)))

The second restricts h along A → D² A before applying k. In the
first expression, η-expanding k gives h(λy. k(λx. y(x))).
Both expressions link the same atomic occurrences. The dependency
through the inner argument prevents either inner call from escaping.

Here is a finite separating interpretation. Take modules over
R = 𝔽₂[u,v]/(u²,uv,v²) with tensor over R, unit R and D M = Hom_R(M,R).
Currying a bilinear pairing gives the required dialogue bijection,
and evaluating a linear map R → R at 1 gives ε, with inverse sending
r to multiplication by r.

Let V = (u,v) and A = R/V. The elements annihilated by V are exactly
V, since multiplying by u detects the constant coefficient. Thus a
linear map A → R is determined by the image of 1 in V. More generally
for any module killed by V the maps to R are precisely the 𝔽₂-linear
maps to V. Consequently

    D A   = V
    D² A  = End(V)
    D³ A  = Hom(End(V), V)

where the last two spaces are over 𝔽₂. Double-negation introduction
sends 1 to the identity matrix. In the basis (u,v), take k to swap
the basis vectors and h to send a matrix M to M₁₁ u. Then

    h(k)       = 0
    k(h(id_V)) = k(u) = v.

So identifying the units alone cannot identify these two orders.
An atomic matching alone loses information even without generators.

### Implementation and limits

`direct` folds structural FREE arrows into a typed evaluator.
Reflection supplies fresh wires and consumers. Quotation applies a
consumer to a fresh argument block, partitions its calls by dependence
on that block, then abstracts the local slots. For a block of width
zero it runs the computation and emits no binder. Conversely a
reflected consumer of such a block must still run the argument's
computations. Sorting takes place after local names become bound
indices, so the order depends only on the final syntax.

The standard law tests also use opaque commands to generate examples.
The evaluator is typed, while the quoted syntax erases types and
linearity witnesses. The finite model separates a particular pair.
[Composition of structural IsoMix arrows](Duploid/IsoMixComposition.md)
gives the normalisation and readback argument for the structural
fragment. The opaque test operations are outside its scope.

### Games, scopes and canonical proof nets

Which part of an interaction survives as an observable dependency?
The answer depends on what counts as an event.

* [Melliès, Game semantics in string diagrams](https://www.irif.fr/~mellies/tensorial-logic/1-game-semantics-in-string-diagrams.pdf)
  gives the free dialogue category. Its opening move for D I distinguishes
  two objects that IsoMix makes isomorphic.
* [Castellan, Clairambault, Rideau and Winskel, Games and Strategies as Event Structures](https://arxiv.org/abs/1604.04390)
  gives a compact closed category. Taking its compact dual as D
  would make double negation invertible and lose our two orders.
  This objection concerns that choice of dual. Event structures
  themselves are a more general technique.
* [Murawski and Ong, Exhausting strategies, joker games and full completeness for IMLL with Unit](https://doi.org/10.1016/S0304-3975(01)00244-4)
  study the free symmetric monoidal closed category, treating the
  unit as a special move. There is a reason to look at precisely
  this logic, even though we only have negation.

#### Why intuitionistic multiplicative linear logic with unit applies

Translate D A to A ⊸ I. This preserves the IsoMix operations by
currying, evaluation and the canonical isomorphism (I ⊸ I) ≅ I.
Here is an argument that the translation reflects equality on our
structural arrows. Take K to be the small free IsoMix dialogue
category. In presheaves on K with
[Day convolution](https://ncatlab.org/nlab/show/Day%2Bconvolution),
Yoneda is fully faithful and strong symmetric monoidal. At each X,

    [y A, y I](X) ≅ Nat(y X ⊗ y A, y I)
                  ≅ K(X ⊗ A, I)
                  ≅ K(X, D A) = y(D A)(X).

The last bijection uses the chosen ε, so the comparison intertwines
evaluation and the choice of unit isomorphism. The representation
also fixes currying. Thus we can interpret the whole closed calculus
in presheaves and recover the Yoneda image on our fragment, up to
these object isomorphisms. An equality proved there in the free
closed calculus must already hold in K. Conversely every IsoMix
equation holds in the closed calculus under this translation.
This argument imposes no extra closed structure on K.

For objects in the translated grammar, cut elimination also gives
a route back on arrows. In a cut-free sequent proof all implications
are subformulas of the boundary, hence have codomain I. Right
introduction is our currying. Left introduction evaluates a consumer
on the argument supplied by the first premise and passes the resulting
unit to the second premise. Tensor, exchange and unit need only the
monoidal structure. This argument is specific to the structural
signature. It does not yet account for equations on generators.

#### What the jumps record

[Acclavio, Heijltjes and Hughes, Canonical Proof Nets for Intuitionistic Multiplicative Linear Logic](https://arxiv.org/pdf/2611.24235)
give a directed test (Definitions 3.6 and 3.8), unique maximal
extension of a correct linking (Theorem 4.6) and canonicity for
independent rule permutations (Theorem 4.9). Their §6 discusses
the same triple-negation distinction as above. The following
specialisation to our syntax is our argument.

First normalise the object boundary up to unitors and D I ≅ I.
Use the empty antecedent for an empty source. Retain the I on
the right of every remaining A ⊸ I. Give the conclusion positive
sign and the assumptions negative sign. A domain flips sign.

| Occurrence | Reading in the evaluator |
| --- | --- |
| Negative atom linked to a positive atom | Wire from a slot to its use |
| Negative A ⊸ I | Call head with an ordered argument block |
| Its negative I | One jump specifying where the call belongs |
| Positive A ⊸ I | Binder introducing its domain ports |
| Its positive I | Scope of the binder's body |
| Root of the conclusion | Scope of the outer calls |

The graph follows a wire from its source to its use. Positive tensor
joins paths and negative tensor branches. A call routes its argument
to its result unit, then follows the jump. A binder routes its body
unit out through the implication. Its domain starts a separate path
for each bound port. Correctness requires acyclicity, reachability of
the conclusion and, for each binder, passage through its body unit
on **every** maximal path from its domain.

A jump can slide along an outgoing graph edge when correctness
survives. At a maximal linking it cannot end at a negative node
(Remark 4.4). A positive node other than the conclusion or a body
unit has one outgoing edge and no scope check requires visiting
that node, so a jump can slide past it. Thus only the scopes in
the table remain. In particular multiple jumps can land on the
same unit. There is no ordering among them.

A jump to a body unit can move one step further exactly when no
port of that binder reaches the jump's source. Moving it skips
only that unit, which is exactly the required checkpoint for this
binder. In the reduced grammar a port's path follows its unique
use and then the enclosing calls and binders. This explains why
the code tests for a free occurrence *anywhere* in a call, even
inside a callback. It also suggests the inverse. Start at the
conclusion, recover ordered values from the formula, and at each
scope collect the calls whose jumps end there. Recursively read
their argument formulas. The path condition puts each use in scope,
and maximality keeps a call inside only if it uses that binder.

#### Why hiding alone can give too much order

Suppose a single event represents the invocation of a consumer w
of two blocks. Write the blocks as u and v, each of type D A ⊗ A,
and let e evaluate such a pair.

    w = λ(u,v). (e(u) ∥ e(v))
    f = λu. w(u,v)                    -- v supplied from outside
      = λu. (e(u) ∥ e(v))
      = (λu. e(u)) ∥ e(v).

If the opening of u precedes the invocation of w, and that invocation
precedes both calls, restricting the transitive order to the visible
events still orders the opening of u before e(v). The last equality
shows why this dependency is spurious. For the restriction operation
compare [A Tale of Additives and Concurrency, §3.2.1](https://pageperso.lis-lab.fr/pierre.clairambault/papers/mall.pdf).
This rules out that particular assignment of events and hiding.
It leaves open a finer-grained game presentation. In net terms the
cut removes a shared binder and we have to maximise jumps again.

#### Checks and composition

[IsoMixNets.hs](Duploid/IsoMixNets.hs) enumerates atomic bijections
and every possible jump target, checks correctness, and discards
any net admitting a correct one-edge extension. Independently it
tries only scope targets, reads the syntax, and checks scoping,
coverage and dependence. The two sets of linkings agree for all
2,055 pairs of reduced ordered forests with one atom label and up
to seven atom and negation nodes in total. The oracle also compares
whole sets of readbacks with explicit FREE terms for the three
examples in the tests. This is a bounded check of the representation.
[The composition proof](Duploid/IsoMixComposition.md) relates direct
evaluation to substitution, then to cut elimination and maximal
extension. It explains why we may delay extension to the end and
how the graph comparison checks actual composites of FREE arrows.

## From polarised edges to one-sided commands

[Polarised.hs](Duploid/Polarised.hs) connects the shifted unary syntax
to hereditary substitution. The typed translation also interprets the entire unary signature
inside the structural FREE category using explicit operation parameters.

### One consumer per occurrence

Write |p| and |n| for the translations of positive and negative objects.
Keep their atomic alphabets disjoint. Both changes of side introduce D.

    |Thunk n|  = D |n|
    |Return p| = D |p|

A command at (p,n) has two data ports x : |p| and y : |n|. An edge
e : u → v gives an operation with input block |Pos u| ⊗ |Neg v|.
Calling e means supplying both arguments to an opaque consumer.
For example a positive edge A → B takes an A and a continuation D B.
Treating e as an ordinary value map A → B would lose this distinction.

The operation label remembers the original edge. In particular Flip
and Pause remain distinct even though their command types agree.
In the named syntax an operation is a constant head. In structural
FREE we instead give each occurrence a fresh linear input of type
D (|Pos u| ⊗ |Neg v|). Applying that input is just applyDual.
This is an open term, with no new constructors in FREE.

### Translating raw cuts

Write λ for a one-sided binder. The following equations specify
`translate` directly on raw terms, without calling `compile`.

    identity at P, Delay, Wrap     y(x)
    identity at N, Force, Unwrap   x(y)
    Generator e                    e(x,y)
    ThenP f g                     f(x, λa.g(a,y))
    ThenN f g                     g(λb.f(x,b), y)

The first two rows are typed at their respective endpoints. In the
last two rows the displayed applications of f and g denote substitution
into their free ports. At a positive cut substitute for y in f, at a
negative cut substitute for x in g. Substitution fixes all operation
heads and traverses their arguments. A command in this unary fragment
can pass a consumer variable directly. This is shorter than the
fully η-expanded convention of the structural normaliser.

To compare with the free adjunction, read y(v) as AtValue, x(k) as
AtContext and e(v,k) as Call. On the value side x is VId and a binder
is Box. On the context side y is KId and a binder is Stack. Opening
a binder replaces just its port, leaving the other port in scope.
Contracting λb.x(b) and λa.y(a) implements the two exceptional
identity cases of index and coindex. The resulting observation is
`Shape` at fixed endpoints, with distinct labels for distinct edges.

The reason the recursive clauses align is visible at each possible
head. Substituting for x in e(v,k) acts only on v, and substituting
for y acts only on k. At y(v), replacing x again acts on v. Replacing
y by λa.c instead exposes the cut c[v/a], the clause for rmap of
a Stack on AtValue. Dually at x(k), replacing y acts on k and
replacing x by λb.c exposes c[k/b], the lmap of a Box on AtContext.
The two η contractions act as identity substitutions. The tests
compare these two algorithms on all 47,440 raw terms through five
leaves in the six-vertex signature, including double shifts.

### A mixed cut in structural FREE

For f = Flip, g = ReadBit and k = AtFalse the common ordered inputs
are f, g, k, x, y. Writing A and B for the atomic translations, their
types are

    D (A ⊗ D A), D (A ⊗ B), D (D B ⊗ B), A, B.

The two commands reduce to

    ThenP f (ThenN g k)    f(x, λa.k(λb.g(a,b), y))
    ThenN (ThenP f g) k    k(λb.f(x, λa.g(a,b)), y)

The head of the first command is f and the head of the second is k.
The test builds both as typed FREE arrows using the two cut operations
on open pairings. It reassociates the parameter block to give the same
source type, runs both structural folds, opens the empty result binder
and names the five slots. Each agrees literally with the corresponding
raw translation. Here all residual data variables are atomic. The
earlier Boolean example observes the difference as False versus True.

### Compiling every shifted path to open FREE

`compileOpen` takes an object witness for the starting vertex, a way to
recover each edge's target witness and a name for each operation. Choose
distinct symbols for atomic vertices and distinct labels for edges.
The target witness of the left subterm supplies the source witness of
the right. GHC checks the data ports at every cut. Only the type of the
operation block Γ is existentially hidden in the result.

    Γ ⊗ (|Pos x| ⊗ |Neg y|) → R

An identity or shift uses Γ = I and evaluates the two data ports in
the order dictated by its polarity. An edge contributes a singleton
block. Both cut operations concatenate blocks from left to right.
A positive cut curries the right command with its parameter block
still in scope. A negative cut curries the left command instead.
The uncurried command consumes the result. The order of the slots
therefore follows the source path even when execution starts elsewhere.

This gives a direct induction comparing the translations. At an edge,
evaluation sends the expansions of the two ports to the operation
slot. At a shift or identity it sends the expansion of one port to the
other. At a cut, substitution for the continuation or suspended value
is exactly the substitution in the corresponding named clause above,
with disjoint blocks of parameters carried along. By the expansion
identities in the correctness proof, expanding a variable before the
substitution gives the same η-long result. In particular a shifted
port need not be an atom. The extra binders in its expansion disappear
from the observation by the two universal-head contractions in
`readCommand`, from the innermost binder outwards.

### Repeated operations

There are two different equalities to check. The structural folds
compare **open** terms at fixed slots. The observation of the original
path compares **labelled** commands. For example, two Flips give slots
f₁ and f₂. Exchanging them changes the open normal form.

    f₁(x, λa.f₂(a, y))       f₂(x, λa.f₁(a, y))

Assigning both slots the label Flip makes these commands identical.
Assigning Flip and Pause keeps them distinct despite their identical
command types. Exchanging the labels along with the slots restores
equality. Only occurrences of the same operation are interchangeable.
No permutation of the argument list of a call is involved.

There is no need to enumerate permutations. At fixed data endpoints
each operation slot occurs once, as a head, in the scoped normal form.
Replace that occurrence by its label while preserving bound indices.
If two resulting labelled trees coincide, matching corresponding head
positions gives a bijection of their operation slots preserving labels
and hence types. Conversely any such renaming disappears on filling.
This argument uses linearity and the fact that labels identify their
original edges. It compares normal forms before the unary projection.
It does not assert that every term with extra free inputs comes from
a path, or that operations of general multiport type have been added
to the source calculus.

The test compares both structural folds before filling, then compares
the observed command with the adjunction compiler. The six-vertex
example has 4,726 paths through four leaves and 47,440 through five.
Both bounds passed. The routine test uses four leaves plus explicit
five-leaf mixed cuts with repeated operations. In GHCi with
`*Examples.Duploid` in scope, `openThrough 5` repeats the longer run.

## The image of the free duploid

Fix the original endpoints x and y and a list of generating edge
occurrences. Keep the identity and endpoints of each edge. Use distinct
atoms for distinct base objects, including across polarities. Write
p and n for the two sorts of translated data ports.

    p ::= A⁺ | D n
    n ::= B⁻ | D p
    O(e : u → v) = D (|Pos u| ⊗ |Neg v|)
    Γ = O(e₀) ⊗ … ⊗ O(eₘ₋₁)

**Every structural dialogue arrow** of the following type comes from a
shifted duploid path up to a permutation of Γ and monoidal coherence.

    Γ ⊗ (|Pos x| ⊗ |Neg y|) → R       where R = D I

With occurrence numbers fixed, the exact image consists of commands
whose inorder traversal reads 0 through m−1 in sequence. After filling
slots with labels, compare the traversal with the prescribed word of
labels instead. This allows exchanges of repeated occurrences of the
same edge.

### Why there are only two data ports

Give A⁺ weight 1 and B⁻ weight −1. Tensor adds weights, I has weight
zero and D reverses the sign. Structural arrows preserve weight by
induction on their construction. In particular evaluation consumes a
pair of opposite weights and transposition moves a factor across the
arrow while reversing its sign. Thus every p has weight 1, every n
has weight −1 and every operation slot has weight zero.

Start with the focused normal form above. Strip the empty binder of
D I, leaving a command with data variables X : p and Y : n and some
operation slots. Its head must be one of these variables.

* An operation e takes a pair of arguments v and k. The subterm for v
  must have weight 1, so it uses X and some slots. The subterm for k
  must have weight −1, so it uses Y and the remaining slots. Linearity
  determines the partition from the occurrences in the given term.
* If Y : D p′ is the head, its argument v uses X and all the slots.
  If X : D n′ is the head, its argument k uses Y and all the slots.
* At an atomic result the argument is the matching variable alone.
  At a shifted positive result D n′, abstract a fresh Y′ : n′.
  The body is again a command, now on X and Y′. Dually a shifted
  negative result D p′ binds a fresh X′ and retains Y.

This exhausts the focused grammar. In particular no argument introduces
a bound operation slot. Allowing η-short identities gives exactly

    c ::= Y(v) | X(k) | e(v,k)
    v ::= X | λY′.c
    k ::= Y | λX′.c

These are Input, Output and Node in the adjunction normal form.
The two argument grammars give identities, Box and Stack. Distinct
signed atoms and the unary shift grammar let us recover the port types
uniquely within each sort. We retain x and y because passing to Pos
and Neg can forget which original endpoint supplied a port.

### Reading a path back

Polarised.readPath takes a well-typed normal form at this boundary.
Read identities as identity paths and abstractions by recursively
reading their bodies and applying the corresponding shift. At a Node,
use encode on the original edge and compose with the paths for its
value and stack on the respective sides. Input and Output use just
the corresponding side. Induction on this grammar gives back the
original command on recompilation, up to η and the numbering of slots.

To recover that numbering, traverse v, then e, then k at e(v,k).
At either data head traverse its sole argument. Binders preserve the
body's order and identities contribute the empty word. This is path
order, which can differ from evaluation order.

To see necessity, include the free data occurrences in the traversal,
placing X before k in X(k) and Y after v in Y(v). X is always first
and Y last, ignoring bound occurrences. A positive cut substitutes
the right stack at the final Y of the left command. A negative cut
substitutes the left value at the initial X of the right command.
Both concatenate the two operation words in path order. If substitution
creates a β-redex at the head, contracting it makes the opposite
substitution at the inner port, so the same argument applies by
induction on the cut type. η-contraction removes no operation.
Hence compilation preserves the generator word. Together with readback
this proves the fixed-order criterion without searching permutations.

For example, give ReadBit slot 0 and Flip slot 1, with endpoints V0
and N0. The only command is

    Flip(X, λa.ReadBit(a,Y))

Its traversal is [1,0]. The path performs Flip followed by ReadBit.
Exchanging the two operation inputs recovers the given open arrow.

The reverse test starts from game inhabitants independently of path
generation. Across six choices for each endpoint and all lists of up
to two slots from five edges, it checks 1,116 boundaries. All 592
inhabitants recompile with their original slot numbers restored.
There are 22 with no slots, 72 with one and 249 in each two-slot order.

The hypotheses matter. Identifying a positive and a negative atom
would allow e(Y,X) when both inputs have that same atom. The source
cannot exchange these roles. Tensor-valued data and general multiport
operations also lie outside this argument.

## Extending the image to tensor and par

In the two-category presentation, take positive tensor and transport
it to negative par as above. Write P and N for blocks and p and n
for individual ports. The empty blocks represent I and ⊥ respectively.

    P ::= [p₁,…,pᵣ]       p ::= A⁺ | D N
    N ::= [n₁,…,nₛ]       n ::= B⁻ | D P

Both blocks flatten to tensor in the one-sided representation. D here
implements a shift. In particular ↑(A ⊗ B) is one negative port that
takes two arguments, whereas ↑A ⅋ ↑B consists of two negative ports.

At a boundary containing P, N and linear slots e : D(Pₑ ⊗ Nₑ),
the focused grammar gives the following exact description.

* Choose a head from the context. A shifted positive port takes a
  negative block, a shifted negative port takes a positive block,
  and an operation takes its two blocks in order.
* Partition all remaining occurrences among the individual arguments.
  An atomic argument consumes just a matching variable. An argument
  of type D B binds the whole block B simultaneously and continues
  with a command on those fresh ports and its share of the context.
  The empty block still introduces a command with a nullary binder.
* Use every occurrence exactly once. Exchange is available in the
  context. The positions in a head's argument list remain fixed.

Necessity follows by peeling off the head of the focused form. The
subformulas of each argument are again in this grammar. Conversely
each partition is implemented by symmetry, the arguments by identity
or currying, and the call by tensor and evaluation. Thus the grammar
is exhaustive for structural arrows at these boundaries. This does
not establish a universal property for a multiplicative duploid.

### A tensor consumer exposes sequencing

Take distinct positive atoms Aᵢ with variables xᵢ, one step
fᵢ : D(Aᵢ ⊗ D Aᵢ) per atom, and k : D(⊗ᵢ Aᵢ). For two inputs
the entire hom-set consists of

    f₁(x₁, λa.f₂(x₂, λb.k(a,b)))
    f₂(x₂, λb.f₁(x₁, λa.k(a,b)))

In general there are exactly n! commands. The atomic arguments of k
leave no room for any steps, so k must come last. Each remaining fᵢ
can be the next head, consumes its unique input, and binds its
replacement in the sole continuation. Induct on the remaining steps.
The final tuple is always in the same order. Even with the operation
slots fixed, different schedules have different focused forms.

### A tensor of thunks exposes branching

Take positive inputs x : A and z : B, negative y : Y and slots

    h : D(D C ⊗ D E ⊗ Y)     f : D(A ⊗ C)     g : D(B ⊗ E)

where C and E are distinct negative atoms and all five atoms differ.
Only h can start. Its two thunks supply the missing ports for f and g,
forcing the unique command

    h(λc.f(x,c), λe.g(z,e), y)

Neither branch encloses the other. The syntax specifies which thunk
occupies each argument position and leaves their relative execution
order unspecified. A traversal of the operation slots alone loses this
distinction. The Games tests compare complete scoped terms for both
examples, including all six schedules for three steps.

## Generating focused commands by multiport cuts

Every command in the preceding grammar can be built from bare heads,
exchange, tensor/par coherence and the two multiport cuts. A bare
data head is the shift pairing on a whole block. A bare operation
head is the generating edge applied to fresh ports. In the open
translation both have the same shape, evaluation on D A and A.
The operation slot stays free throughout the construction.

The useful induction statement includes spectators. Given a focused
argument v on X producing A, and an already constructed command k
on A and B, construct a command on X and B whose interpretation is

    plug(v,k) = k ∘ (⟦v⟧ ⊗ id_B).

Here B contains everything else, including the head and any arguments
already filled. The equation specifies the result. The construction
does not take an arbitrary arrow ⟦v⟧ as a primitive.

* Variables and the empty tuple require only routing.
* For a pair (u,v), expose the first block and fill it with u, keeping
  the second block and B as spectators. Exchange to expose the second
  block, fill it with v, then restore the context order. By tensor
  functoriality this has the required interpretation. Filling disjoint
  slots in the other order gives the same arrow.
* For a binder on T, recursively construct its body h on X and T.
  The hole in k has type D T. Up to unitors the negative cut has
  premises H(X,T) and H(D T ⊗ B,I) in one-sided notation, where
  H(U,V) here abbreviates H(U,¬V). Its result on X and B is

      (x,b) ↦ k((λt.h(x,t)), b).

  Equivalently, turn the sequents and use the positive cut with
  premises H(I,D T ⊗ B) and H(T ⊗ X,I). The same equation follows
  by transposition. T can be empty or contain arbitrarily many ports.
  No splitting of the binder or double-shift cancellation is needed.

For a command, start with the bare head and plug its argument tuple.
The recursive calls only visit proper subterms. This proves generation
by mutual induction. In the signed presentation use a positive cut
at ↑P and a negative cut at ↓N. The one-sided implementation can
turn either presentation around using the Dialogue structure.

For example, to build h(λc.f(x,c), λe.g(z,e), y), start with
h(u,v,y). Cut f into u and g into v. Reversing those construction
steps leaves the two sibling binders in place. Changing the nesting
of the two steps in the tensor-consumer example instead changes
which operation is the head. This explains why the former exchange
is sound even though the two schedules in the latter are distinct.

Games.assemble and Games.plug implement this induction in FREE using
Multiplicative.positive and Multiplicative.negative. The tests alternate
orientations with depth and try both starting choices. They check
scoped syntax and game wiring on 397 commands on atom-free input
forests through seven nodes, plus the labelled examples above.

This is a generation result in the structural Dialogue model. A free
multiplicative duploid presentation still needs equations sufficient
to identify any two derivations with the same focused form.

## Four cut equations for the one-sided presentation

Fix the signed block grammar above. Present derivations by bare heads
h(a) on a block of distinct wires a and the following cut constructor.

    C [x ← a.D]

Here x is a free shifted port in C. The matching block a is free in
D and becomes bound by the cut. The result uses the other ports of
both premises, once each. If x is ↑P this is the positive cut with
C first. If x is ↓N it is the negative cut with D first. A generating
operation is a fixed head and cannot itself be cut. Exchange and
monoidal coherence are built into named linear contexts. Keep argument
order, boundary names and operation occurrences fixed. Work up to
renaming bound wires, taking all names fresh across premises.

**Claim.** For these derivations, equality of open focused forms is
exactly the congruence generated by the four schemas below. This
presents the kernel of the translation without mentioning games or
the operations of a Dialogue category in the equations.

1. Exchange two cuts on separate free ports x and y of C.

       C [x ← a.D] [y ← b.E] = C [y ← b.E] [x ← a.D]

2. Slide a cut into its supplying premise when y belongs to D outside
   the bound block a.

       C [x ← a.D] [y ← b.E] = C [x ← a.(D [y ← b.E])]

3. Cancel a cut at the head of a bare pairing. The right side
   simultaneously renames the entire block, in order.

       x(u) [x ← a.D] = D[u/a]

4. Cancel a forwarding pairing for a fresh free wire z of the same
   type as x.

       C [x ← a.z(a)] = C[z/x]

The two pairing laws include empty blocks. A forwarding permutation
is not an identity. In the first two laws linearity and the indicated
port membership are essential. In particular neither law changes
f(x, λa.g(y, λb.k(a,b))) into the schedule with g at the root.

### Soundness and completeness

Interpret a cut by substituting the abstraction of D over a for x.
The first two laws are respectively independent substitution and
substitution inside the unique supplying body. The last two are β
on variables and η for a whole block. Hence all four preserve the
focused form, by the earlier correctness argument.

For the converse, choose a representative for each focused command.
Start with its bare head. Leave variable arguments as wires. For each
binder argument, cut the recursively represented body into a fresh
placeholder in that position, proceeding in argument order. Call the
result a spine. The following lemma suffices.

**Cut lemma.** A cut between two spines is equal by the schemas to
the spine of its hereditary substitution. Temporarily allow wires of
shifted type, so no η-expansion is required during the induction.

Induct lexicographically on the size of the type of x and the size
of the receiving spine. Linearity gives three cases.

* At an unfilled argument, insert the cut in argument order by (1).
* Inside an argument body, commute past the other arguments by (1)
  and slide inside by (2). The receiving spine is now smaller.
* At the head, commute the cut past every argument cut by (1).
  The bare pairing is exposed. Apply (3), then replay each displaced
  argument cut on the renamed supplier. Every replay cuts a port
  from the block under the original shift, hence a strictly smaller
  type, even if the new receiver is larger. For an empty block
  there is nothing to replay.

This procedure uses the symmetric equations in a chosen order. It
does not assert termination of unrestricted bidirectional exchange.
Structural induction on a raw derivation now eliminates all cuts
except the spine constructors. Finally use (4) backwards to expand
each remaining shifted argument wire into a forwarding binder.
Recurse on its strictly smaller argument types. Order the resulting
cuts by (1). The result is exactly the spine of the η-long focused
form, unique up to fresh names. Thus two equal focused forms supply
a common equational derivation target.

This proves completeness for the specified bare-head and cut syntax
relative to open structural equality. To obtain an abstract categorical
universal property one still has to specify the target models and
structure-preserving maps, and relate their operations to this syntax.

### Executable checks

[CutEquations.hs](Duploid/CutEquations.hs) implements the spine lemma
using named ports. It shares the scoped input/output syntax with
Hereditary, but performs no hereditary substitution calls. Games
compares both algorithms with interaction and hiding. For each of
6,774 bounded composites it fills the middle ports in both orders,
then repeats with η-contracted premises and compares η-short results.
Separate checks keep all six three-step schedules distinct and
distinguish forwarding from exchanging a pair.

## What the four equations reconstruct

The relevant published comparison is a **dialogue chirality** on the
two-category side and a **dialogue duploid** on the direct-style side.
See Mangel, Melliès and Munch-Maccagnoni,
[Definition 1.2](https://arxiv.org/pdf/2502.13033#page=9) and
[Definition 8.3 and Theorem 8.4](https://arxiv.org/pdf/2502.13033#page=22).
Theorem 8.4 transports structure between these settings. The following
comparison with our four schemas is a separate argument.

### From the signed syntax to an adjunction

Take the block grammar, named linear contexts and the four equations.
Use tuples of focused arguments as auxiliary syntax. In the structural
fragment define

    V(P,Q) = positive tuples Q on positive variables P
    C(M,N) = negative tuples M on negative variables N
    H(P,N) = commands on positive P and negative N.

Notice the reversal in C. Compose by simultaneous substitution in V
and reverse substitution in C. The cut lemma implements substitution
of a binder, and wires act by renaming. Substitution is associative
on tuples by the focused substitution lemma above, and forwarding
gives identities. Concatenation on disjoint contexts is bifunctorial
by exchange. The empty blocks are units and permutations give the
symmetries. This gives two symmetric monoidal categories.

Substituting in either context acts on H. The two actions commute
since the contexts are disjoint. Abstracting the negative or positive
block respectively gives

    V(P,↓N) ≅ H(P,N) ≅ C(↑P,N).

The inverse applies the single shifted argument to fresh wires.
Head cancellation and forwarding give the inverse equations. Sliding
gives naturality in the spectator context, and transport across these
bijections defines the shift functors on arrows. Thus ↑ is left
adjoint to ↓. This construction needs neither a chosen dual atom nor
a way to move a spectator from one side to the other.

### Why the implication from dialogue holds

In a dialogue chirality, transport C along the monoidal equivalence
to V opposite. The coherent currification moves the ports of a
command into one context. There a shifted argument is represented by
abstracting a block into a return-object exponential, and each cut
acts by precomposing at the selected slot. In this interpretation
exchange is tensor interchange, sliding is naturality of abstraction
in the remaining context, and the two pairing laws are the two
inverse equations of representation. Transport back along the
equivalence preserves equality. The same argument applies via the
chirality of a dialogue duploid, with the cuts interpreted as above.
It does not require arbitrary effectful arrows to commute.

### A missing moved identity

The converse fails already without generators. Fix a positive atom A
in the disjoint signed grammar. There is a command k(x) in H(A,↑A).
Currification with empty left spectator would send it to

    H(I, A* ⅋ ↑A).

But H(I, N ⅋ ↑A) is empty for **every** negative block N in this
grammar. Start with only negative variables. Every possible head
takes positive arguments. A shifted positive argument binds only
more negative variables, so by induction no positive variable is ever
in scope. The port k of type ↑A must be used. In η-long form it must
be a head somewhere, and its atomic argument requires a positive A
variable. This is impossible. The proof uses the absence of operation
heads and applies even to blocks with units and arbitrarily many shifts.

Thus no choice of N inside these negative objects can realise the
required bijection for this H. Adding equations between existing
derivations cannot populate an empty hom-set.

### A one-sided extension

Keep a separate colour for every original base object. Allow its
dual occurrence on the other side, carrying the same colour. Work
on one-sided blocks and allow wires to match by colour there. Moving
a port retains its underlying tree, including every shift. A change
of side does not add a D node. In particular A* and ↑A differ.

Take K to be the one-sided tuple category, V = K, C = K opposite,
and H(P,N) the commands on the concatenated block P,N. Now the
equivalence is identity on underlying blocks. Currification just
regroups P,U,N as P and (U,N), so naturality follows from substitution
and the tensor and unit coherence diagrams reduce to list equality.
The same representation argument gives the adjunction. This is a
dialogue chirality and hence induces a dialogue duploid by Theorem 8.4.
The four cut schemas still apply after flattening. The extra choice
is the one-sided typing and routing convention. A two-sided syntax
with explicit moves would need to account for their coherence.

Games checks all 515 negative blocks through five nodes with one
atom of each sign. None supplies the moved identity. In the extension
the context A*,↑A has exactly one command. The test moves the original
pairing using linDist and recovers it with linDistInv. A binary head
on two distinct colours admits only straight wiring, whereas two
occurrences of one colour admit both permutations. Unrelated positive
and negative generators therefore must keep distinct colours.

This gives a model and an obstruction for the signed presentation.
It leaves the universal property of the extension with arbitrary
generating commands open.

## Freely adjoining arbitrary commands

[Generated.hs](Duploid/Generated.hs) implements the following
construction. Fix object colours and a signature Σ with each symbol
e assigned a block Bₑ built from the colours, I, tensor and D. No
equations are imposed on the symbols. Write R = D I. A generator
is a command Bₑ → R. Equivalently, it is a state I → D Bₑ.

This choice covers the four endpoint polarities of an induced
duploid. In the one-sided notation for K and K opposite we get

    P A → N B     A ⊗ B       → R
    P A → P B     A ⊗ D B     → R
    N A → N B     D A ⊗ B     → R
    N A → P B     D A ⊗ D B   → R

Here B on the negative side denotes the object represented by B
in K opposite. Thus an effectful positive generator can examine a
continuation. Interpreting it as a base arrow A → B would restrict
the possible meanings.

### Construction and equality

Let K₀ be the structural free Dialogue category on the colours,
with the normalised pole used above. Keep its objects. An arrow
X → Y in KΣ is represented by a finite list of occurrences and a
structural arrow in K₀

    t : S ⊗ X → Y,       S = ⊗ᵢ D Bₑᵢ.

Identify two representatives exactly when there is a bijection of
occurrences preserving symbols under which their structural arrows
agree, using the canonical symmetry and coherence maps on S. This
is a quotient of open arrows. The Open representation keeps a
tree of slots. Normal implements this quotient by placing the symbol
directly at its head position, as described in
[Generators as typed heads](#generators-as-typed-heads).

Indeed, in an η-long structural tuple every slot is used exactly once
as a head. Mark that head with its symbol and rebase the remaining
free indices on X. A matching pair of marked trees gives the required
bijection by corresponding positions. Replacing the marks by matching
fresh slots recovers equal structural forms. Conversely reindexing
slots together with their symbols preserves the marked tree. This
also handles zero-argument heads, repeated symbols, and occurrences
inside nested binders. Only the occurrence inputs may be permuted.

Composition juxtaposes occurrences and plugs the first result into
the second body. Tensor juxtaposes occurrences and exchanges the
middle blocks. Currying keeps S outside the abstraction, using

    S ⊗ (X ⊗ A) → R    to obtain    S ⊗ X → D A.

All structural maps have empty occurrence lists. A generator e is
represented by its singleton list and evaluation D Bₑ ⊗ Bₑ → R.
Renamings commute with these operations by tensor functoriality and
naturality of currying. For each structural law, give its arrow
variables disjoint lists of fresh slots. Align the lists on both
sides by symmetry. The laws then hold in K₀ with the slots carried
as extra inputs. In particular tensor interchange can reorder slot
lists, and currying past precomposition works by naturality in the
whole spectator block. No copying or discarding of slots is used.

### Extension and uniqueness

Take a lawful Dialogue target L and a chosen interpretation of the
colours. Work with functors preserving the chosen structure strictly.
Let F₀ be the structural fold. For each e choose an arbitrary arrow

    mₑ : F₀ Bₑ → R_L.

Curry mₑ after the left unitor to give qₑ : I → D(F₀ Bₑ). Tensor
one qₑ per occurrence to obtain q_S : I → F₀ S. Define

    F(S,t) = F₀(t) ∘ (q_S ⊗ id) ∘ λ⁻¹.

Naturality of symmetry makes this independent of the representative.
Juxtaposition of lists corresponds to tensoring their states with
the unit isomorphism. Consequently the formula preserves composition
and tensor. Naturality of currying in its first input lets us supply
q_S before or after abstracting A. Empty lists preserve structural
maps, and the evaluation equation recovers mₑ on a singleton.
Generated.interpret implements this formula on Open. After normalisation,
Fold.arrow implements the same interpretation by visiting each Named head
at its actual call site.

For uniqueness, inside KΣ itself curry each singleton command after
its left unitor. The resulting state is represented by its single
slot passed straight through, by η. Tensor these states and supply
them to the structural inclusion of t. The resulting representative
is exactly (S,t) up to coherence. Every extending functor must preserve
this factorisation, so its value is forced by the displayed formula.
In particular interpreting every generator as itself is the identity.
Taking KΣ as target also separates distinct marked normal forms.

### Scope of the universal property

This proves freeness for the specified Dialogue presentation with
command generators. Applying Pole and the induced duploid gives an
extension for every interpretation into a duploid of this form. It
preserves the two cuts because both are defined from the preserved
structure. Uniqueness here is among interpretations induced by the
structure-preserving Dialogue folds. To claim initiality for arbitrary
dialogue-duploid functors one would also need a result about those
functors and the comparison equivalences, including their choices
of coherence. Object-level equivalence of models alone is insufficient.

The tests exercise the extension in CPS Bool and in KΣ itself.
The mixed-cut witness uses f that complements the continuation's
answer, g that always answers False and a middle pairing comparing
two bits. The two outer heads are respectively f and g, so the two
bracketings answer True and False. The same signature also tests a
nullary generator, repeated calls, exchange and all 256 Boolean
interpretations of a positive step.

## Which duploid functors come from folds?

There are two different answers depending on the comparison maps.
[Mangel, Melliès and Munch-Maccagnoni, Definition 3.5](https://arxiv.org/pdf/2502.13033#page=14)
requires a duploid functor to preserve polarity, identities, composition,
thunkability and linearity. Their
[Definition G.1](https://arxiv.org/pdf/2502.13033#page=42) adds lax
tensor, colax par, an invertible comparison for negation and a square
for currification. This is more general than preserving the chosen
structure strictly.

### Recognising the values of the free source

Write DΣ for the duploid induced by KΣ above. For f : X → P B
expose the command c on Pos X and a fresh k : D B. Then

    f is thunkable  iff  the head of c is k.

For necessity take u = up at P B and d = down at N (D B).
Thunkability implies

    (d ◦ u) • f = d ◦ (u • f).

With a fresh q : D(D(D B)), the respective commands are, suppressing
the inputs from Pos X and writing b for the entire B block,

    c[k := λb.q(λk′.k′(b))]          q(λk.c).

If c has any other head, substitution in its arguments cannot
replace that head by q. The two forms differ even after forgetting
occurrence indices, since q is a fresh data port. If the head is k,
linearity leaves a tuple v independent of k and c = k(v). This is
exactly fromThunkable v. Substitution of v commutes with the later
cut by the substitution lemma, proving full thunkability. This covers
the empty B block and suspended effects in v.

Dually, g : N A → Y is linear exactly when its command calls the
source port of type D A at the root. Use undown at N A preceded by
unup at P (D A) for the mirrored probe. Arrows into negatives are
automatically thunkable and arrows out of positives automatically
linear. The two tests therefore cover all four endpoint polarities.

In particular the category of thunkable positives of DΣ recovers KΣ
on the nose up to the chosen wrappers. Read off v from k(v), with
composition given by tuple substitution. Linear negatives recover
its opposite. This argument uses free normal forms only in the
source. It would be unsafe to assume that evaluation distinguishes
all value arrows in an arbitrary target.

### Strict interpretations into induced targets

Fix a lawful Dialogue target L and use its chosen Pole presentation.
Consider polarity-preserving duploid functors DΣ → D(L) preserving
the chosen shifts and their maps, tensor, par, units, symmetry,
negation and currification strictly. These are conditions on the
operations of the duploid. No underlying value functor is assumed.

**Claim.** With this convention the functors correspond bijectively
to assignments of colours in L and meanings Bₑ → R_L for all symbols
at the resulting types.

* Existence. Use the unique Dialogue fold, then apply it to the
  one-sided pairing representing each arrow. Identities, shifts, both
  cuts and the other structure are built from the preserved operations.
  The head criterion shows that every thunkable map in the source is
  sent to a thunkable one, since the image of k(v) still passes a value
  to k. The dual argument gives linearity. This checks the extra
  requirement of Definition 3.5 even when effects collapse in L.
* Recovery. Read the colours off positive objects. View each command
  e as a map P Bₑ → N I using the right unitor. Its image gives the
  required meaning, again removing the unit. This reads a command
  directly and needs no inverse to the target's value embedding.
* Uniqueness. Strictness fixes the objects recursively. Move all data
  ports of a command to one side with currification. Its focused
  representative is generated by bare heads and cuts as proved above.
  A bare data head is the shift pairing up to exchange. A bare symbol
  is one of the recovered commands up to moving its ports. Each
  remaining binder is filled by a multiport cut, built from shifts,
  composition, transport of ports, and tensor or par on spectators.
  Thus agreement on the assignments forces agreement on every command
  by induction. The endpoint bijections E and B above extend agreement
  to every duploid arrow. Finally the Dialogue extension theorem gives
  uniqueness of the inducing fold.

The proof avoids requiring that an arbitrary duploid functor extend
to raw target value maps by inverting fromThunkable. In the case
where both ends are free one can also restrict to thunkable positives
and read the underlying value maps directly.

### A lax functor outside the strict result

Take the compact closed category of finite relations, using polarity
tags in its induced duploid. Send every object to the two-element set
S with the corresponding tag and every arrow to the identity relation
on S. All target maps are thunkable and linear by associativity. The
identity assignments preserve compositions and are natural for the
constant action. Use the self-duality of S for the duality comparison.

Use the partial equality merge m : S × S → S for the lax tensor
comparison. It sends (s,s) to s and is undefined on unequal pairs.
The unit relates the singleton to both elements. Use their converses
for colax par. These satisfy the monoid and comonoid equations since
any iterated merge succeeds exactly on constant tuples, with the
unit contributing the unique matching element. The currification
square of G.1 reduces to bending one leg of merge to obtain copy.
Both relations on triples hold exactly when all three entries agree.

Copy followed by merge is identity, but merge followed by copy loses
the mixed pairs. The tensor comparison cannot be inverted. Even the
image of the tensor unit has two elements rather than one. This
functor cannot arise from a strict fold or be isomorphic to one.
This example does not settle strictification for invertible comparisons.

Games checks the single-probe criterion against independently generated
game inhabitants through six nodes in the two unshifted blocks.
Generated tests both polarities on opaque command heads and checks
the comparison square and failed inverse in the library's FinRel.

## Strong symmetric interpretations

Here is a strictification argument for the **strong symmetric** case
between the chosen Pole presentations. Take F : DΣ → D(L) as in
[Definition G.1](https://arxiv.org/pdf/2502.13033#page=42), with
invertible tensor and par comparisons respecting symmetry. Use
thunkable linear isomorphisms for the comparisons and their inverses,
as in [Definition 8.1](https://arxiv.org/pdf/2502.13033#page=21)
and its dual. Use the central duality comparison on the corresponding
side (linear on negatives, thunkable on positives). Write

    m : FX ⊗ FY → F(X ⊗ Y)
    n : F(X ⅋ Y) → FX ⅋ FY
    d_X : F(X*) → (FX)*.

Use the same conventions for the units. We keep the original
parenthesised object expressions, and write arrows in execution order.
The claim is that F is isomorphic to a strict fold by a unique
structure-compatible comparison fixing the positive colours. No
comparison for the shifts is supplied as extra input.

### 1. Choose coordinates without going around a cycle

Interpret each colour a by the underlying object of F(P a). Extend
on objects strictly to S by tensor, unit and D in L, keeping the tags.
Define α_X : SX → FX by recursion on the underlying expression.

* At P a use identity. At N a use the inverse of d_(P a).
* At a positive tensor take α on the two factors, then m. At a
  negative tensor (par) take the two comparisons under par, then
  the inverse of n. Likewise use m₀ and the inverse of n₀ at the units.
* At the two copies of D A take the following paths. Primes denote
  the target shift maps.

      α_(P D A) = undown′ ; α_(N A) ; F(down)
      α_(N D A) = unup′   ; α_(P A) ; F(up)

The first composite is thunkable throughout and has positive source,
so is also linear. The second is linear throughout and has negative
target, so is also thunkable. The inverses use the reverse paths
with inverse arrows. Cancellation takes place in the thunkable or
linear subcategory respectively. In particular these are legitimate
changes of coordinates in a non-associative duploid.

Transport F along α, sending f : X → Y to α_X ; Ff ; α_Y⁻¹.
The outer comparisons permit reassociation, and the two copies of
an intermediate endpoint have the same polarity. Thus conjugation
preserves composition. Transport all comparison maps as well. Call
the result G. It preserves both shift pairs strictly by construction.
For instance α_(P D A) ; F(undown) = undown′ ; α_(N A).

The tensor comparison is now identity on positives and the par
comparison identity on negatives. This extends to all arguments by
componentwise naturality. In the Pole presentation tensor first
takes positive representatives, so tensoring undown with an identity
gives the identity on the represented tensor. Apply naturality to
undown in each negative argument. Dually apply it to up in each
positive argument of par. The units are already fixed. Coherence
then fixes associators, unitors on the corresponding sides and
symmetries. The remaining question is the transported comparison
α_(X*) ; d_X ; α_X*, written δ_X.

### 2. Force the duality comparison on positives

In the transported G.1 square, moving a positive factor P A after
applying G agrees with moving it first, applying G, then applying
δ_(P A) on the newly exposed negative factor. Denote this last map
by δ_A. We prove δ_A = id by induction on A.

**Colours.** This is the choice of α_(N a).

**Tensor and unit.** If the comparisons on A and B are identities,
moving the two factors successively commutes with G. By coherence
the same is true of moving A ⊗ B in one step. The square therefore
says that postcomposing a moved image with δ_(A ⊗ B) on that factor
does nothing. For I the same statement follows from the unit law
for moving a port. To detect the comparison at T = A ⊗ B or I,
choose the source arrow by moving backwards from

    undown_T : P(D T) → N T ≅ N T ⅋ N I.

G preserves this arrow and the unitor. Hence undown′_T ; δ_T =
undown′_T. Precompose with down′_T and cancel. The last arrow δ_T
is linear, permitting the required reassociation. This argument
does not assume G is full or faithful.

**Shift.** The two bare pairings

    up_A     : P A     → N(D A)       (x,k) ↦ k(x)
    undown_A : P(D A)  → N A          (k,x) ↦ k(x)

are transposes. Move the entire positive input of each across the
boundary, leaving P I. The two packed commands differ exactly by
the par symmetry. Since δ_A is identity, the square for up_A fixes
its packed form. G preserves par symmetry, so it fixes the packed
form of undown_A too. Now the square for undown_A says that applying
δ_(D A) to the D A factor leaves this pairing unchanged. Exchange
the factors and unpack A. By naturality in the spectator this gives

    up′_A ; δ_(D A) = up′_A.

Precompose with unup′_A and cancel using linearity of δ_(D A).
This is the step that reconciles the two independently chosen
shift coordinates. It uses symmetry explicitly.

### 3. Finish the comparison

Naturality of δ at undown_A, whose dual is up_A, now gives

    δ_(N A) ; up′_A = up′_A

because δ_(P D A) is identity. Postcompose with unup′_A. The first
map is thunkable, so cancellation is valid. Thus the comparison is
identity on negatives too. The G.1 square now gives strict preservation
of currification, and naturality of δ gives strict preservation of
negation on arrows. The strict result above identifies G with the
fold of the transported generators.

Conversely, a comparison from a strict fold to F that fixes positive
colours must use the displayed α. Duality forces its negative colours.
Tensor, par and unit compatibility force its composite blocks.
Naturality at the two shift pairs forces the D clauses. Naturality
at each generator then forces its transported meaning. This is
uniqueness relative to the chosen colour identifications. It does
not rule out automorphisms that change those identifications.

The argument applies to the symmetric, invertible comparisons above.
It does not prove a strictification theorem for arbitrary comparison
maps or arbitrary presentations of the target.

### Finite checks

Multiplicative.shiftComparisons independently permutes the four
Boolean predicates on the two copies of D Bit. For each of 24²
coordinate pairs it tries all 24 candidate comparisons. Exactly one
makes the two packed evaluations agree, and it is the change between
the two coordinates. Multiplicative.tensorComparison uses all Boolean
predicates on a pair. With both factors fixed, only the identity
permutation agrees with moving the factors successively. These tests
exercise the two induction steps, not the general coherence proof.

## Transport to an arbitrary dialogue duploid

Let T be a dialogue duploid in the sense of
[Definition 8.3 and Theorem 8.4](https://arxiv.org/pdf/2502.13033#page=22).
Keep the strong symmetric functors and compatible thunkable linear
isomorphisms of the previous section. Choose a positive object of T
for each colour. The following argument gives an extension unique
up to a unique compatible isomorphism fixing those choices.

There is a point to check in applying the theorem. Its statement
mentions strong monoidal equivalence and duality. We also need the
currification square of [Appendix G](https://arxiv.org/pdf/2502.13033#page=42).
We describe the comparison using the restricted currification of T
and check that square explicitly. Suppress the canonical monoidal
isomorphisms in the formulas below.

### The value category and its pole

Take K to be the positive objects and thunkable arrows of T. Take
C to be the negative objects and linear arrows. The reconstructed
adjunction has profunctor H(X,Y) = T(X,Y) for X positive and Y
negative. This is the reconstruction of
[Theorem 3.7](https://arxiv.org/pdf/2502.13033#page=14). The
restriction of negation identifies K opposite with C by a strong
symmetric monoidal equivalence. Write A* for the negative object
corresponding to A in K. Choose

    D A = ↓(A*)             R = D I.

Here ↓ takes negative objects to their positive representatives.
The representing bijections for the return object are the composite

    K(X ⊗ A,R) ≅ H(X ⊗ A,I*) ≅ H(X,A* ⅋ I*) ≅ H(X,A*) ≅ K(X,D A).

The middle step moves A by χ. The next one uses I* ≅ ⊥ and the
par unitor. The outer steps are the command adjunction. Naturality
gives the action on arrows and the representation equations. Moving
I reduces to the unitor by the unit consequence of χ coherence.
Thus this choice has the normalised pole used by our fold.

More generally, under H(X,B*) ≅ K(X ⊗ B,R), moving A from
H(X ⊗ A,B*) to H(X,A* ⅋ B*) just reassociates the three inputs.
Indeed, unpack B, then move B and A separately or move A ⊗ B once.
These are exactly the two paths of diagram (29). This proves the
currification square for positive, positive, negative arguments.

### Comparison on arrows and shifts

Use E : D(K) → T with E(P A) = A and E(N B) = B*. On commands
use the preceding bijection. On arbitrary arrows first expose the
two command endpoints, translate the command, then restore the
endpoints by the boundary maps of Section 3, “Changing the endpoints”.

The input comparison for N B is the definition D B = ↓(B*).
For the output comparison for P A use the unique linear isomorphism
between (D A)* and ↑A. Both corepresent H(A,−). Indeed at B* we have

    C((D A)*,B*) ≅ K(B,D A) ≅ K(B ⊗ A,R) ≅ H(A,B*).

The symmetry in this formula is essential. The isomorphism matches
the universal arrows, so E preserves both shift pairs after these
identifications. The two profunctor actions match by naturality.
At a positive cut use the corepresenting transpose, and at a negative
cut use the representing transpose. The cut calculation above now
gives preservation of composition. The boundary bijections give full
faithfulness. Every negative object is linearly isomorphic to some B*
and every positive object is already in the image. Testing associativity
against all probes therefore preserves and reflects thunkability and
linearity, transporting probes along these same-polarity isomorphisms.

### Recovering the rest of the comparison

First use only the command square. On thunkable positives the tensor
comparison is identity. On linear negatives the par comparison is
that of the monoidal equivalence. Even their actions on effectful
maps are determined. Write χ_U for moving a right-hand spectator U.
For f : A → B between positives we have

    up_(B ⊗ U) • (f ⊗ U) = χ_U⁻¹ (χ_U(up_(B ⊗ U)) • f).

For g : M → N between negatives we have

    (U* ⅋ g) ◦ undown_(U* ⅋ M)
      = χ_U (g ◦ χ_U⁻¹(undown_(U* ⅋ M))).

These follow from naturality in the retained input and output in
diagram (28). The left sides determine the underlying arrows by the
shift laws. Every χ on the right is at a command boundary. Symmetry
gives the other actions. The extension to general endpoints uses the
positive and negative representatives as in
[Sections 4–5](https://arxiv.org/pdf/2502.13033#page=16).
The comparisons on them are obtained by inserting the shift
comparisons. Coherence reduces to that on the two subcategories
because the intermediate representative isomorphisms cancel.

For duality take the identity comparison on P A. At N A choose the
positive comparison making the duality square for undown_A commute.
Concretely, the dual of E(undown_A) and E(up_A) are both negative
shift introductions into (D A)*, from (A*)* and A respectively.
Compose E(up_A) with the dual of E(down_A) to go from A to (A*)*.
The reverse composite uses the opposite shift maps. Writing the two
introductions and eliminations as uᵢ and eᵢ, the comparison u₁ ; e₂
followed by u₂ ; e₁ reduces to identity. Reassociate past the linear
last arrow e₁, then use NP to expose e₂ ; u₂. The other composite
works in reverse. These positive-to-positive maps are linear. We
defer thunkability until after naturality. The comparison commutes
with the two introductions by NP, and with the eliminations by
linearity of the last elimination.

To extend the χ square, replace a negative retained input by its
positive representative using undown, and a positive result by its
negative representative using up. Naturality in those arguments
reduces the square to the previous one since the induced maps on
commands are bijective. For a negative moved input use undown again.
On the tensor side this is identity on the positive representative.
On the par side it is the dual shift introduction under par, hence
invertible on negative representatives. The square for precisely
this dual shift was imposed in choosing the comparison. This proves
the G.1 square at all polarities.

Finally, naturality of the duality comparison on an arbitrary arrow
follows by applying the two χ squares to naturality in the moved
input. The two candidate composites agree after adjoining a par
spectator and postcomposing a moved command. Here par must preserve
composition with the comparison on either side. The only nonidentity
comparison is positive-to-positive. When it comes first the next map
has positive source and is linear. When it comes last it is itself
linear. In either case the negative representative preserves this
composition. Explicitly insert unup and up at the intermediate
positive object, reassociate past the linear last map and cancel
the inserted shifts. Tensoring the resulting negative maps under par
is functorial in one argument. Take the spectator to
be ⊥ and choose the command whose image under χ is identity. The
remaining operation (− ⅋ ⊥) is faithful on arrows. Up to unitors it
takes an arrow to its negative representative, from which the original
is recovered by the boundary bijection. This argument uses only
naturality at the shift in the preceding step, avoiding circularity.

To finish, write the resulting natural comparison as q : J → L
between the two contravariant equivalences, considered covariantly
on the opposite duploid. For composable probes Lf and Lg, naturality
gives

    (q_X ; Lf) ; Lg = (Jf ; q_Y) ; Lg
                    = Jf ; (q_Y ; Lg)
                    = Jf ; (Jg ; q_Z)
                    = (Jf ; Jg) ; q_Z
                    = q_X ; (Lf ; Lg).

The first rotation has two middle objects of the same polarity.
The second uses linearity of q_Z. Fullness supplies all probes
between image objects. At other endpoints transport along the
thunkable linear isomorphisms of essential surjectivity. Their
components and inverses permit the outside rotations, and adjacent
copies of a transported endpoint have the same polarity. Thus q is
thunkable. Its inverse is natural by cancellation at same-polarity
endpoints and the same argument applies to it. This proves the
required centrality without assuming that arbitrary positive
isomorphisms are thunkable.

### Transporting generators and uniqueness

For a symbol on block B choose a command of T from the interpreted
positive B to I* (equivalently to ⊥). Its representing transpose is
the required K-arrow B → D I. Fold into K, take the induced duploid
map and postcompose with E. An edge at other polarities uses the same
boundary conversion before this step.

Choose a quasi-inverse to E using identity on positives and the
equivalence K opposite ≃ C on negatives. Lift arrows and comparison
maps by full faithfulness, conjugating by the chosen object isomorphisms.
Each coherence or G.1 diagram for the lift holds after applying E
by cancellation of these isomorphisms, hence holds by faithfulness.
The unit and counit are compatible by this construction. Consequently
any competing interpretation lifts to the preceding strong symmetric
case, with the same transported generator meanings. Its unique
comparison fixing the colours descends along E and the counit.
Two different comparisons downstairs would lift to two upstairs.
This also gives independence of the choice of quasi-inverse.

The result concerns strong symmetric interpretations with the stated
comparison conditions. It makes no strict equality claim about chosen
representatives in T. The lax counterexample still applies.

Multiplicative.effectfulActions checks both recovery formulas against
direct continuation passing for all 256 Boolean effects, four pairs
of input bits and sixteen predicates on a pair. This finite check
covers the effectful actions. The transport argument is informal.
