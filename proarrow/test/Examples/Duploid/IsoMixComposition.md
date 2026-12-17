# Composition of structural IsoMix arrows

Let A, B and C be built from object symbols, I, tensor and D. Work
in the free symmetric monoidal dialogue category with a chosen
ε : D I ≅ I. Write Q for [`direct`](IsoMix.hs), ignoring the choice of
slot names and treating the sorted lists of calls as multisets. Let J
be the translation from a quoted result to a linking in
[Games, scopes and canonical proof nets](../Duploid.md#games-scopes-and-canonical-proof-nets).
For structural arrows f : A → B and g : B → C, the claim is

    J(Q(g ∘ f)) = max(eliminate_B(J(Q(f)), J(Q(g)))).

The right side uses the cut and maximal extension of
[Acclavio, Heijltjes and Hughes (AHH), §§3–4](https://arxiv.org/pdf/2611.24235).
Use the same reduced boundaries on the two sides. Tensor reassociation,
unitors and D I ≅ I determine the changes of boundary. This is a
mathematical proof, not a mechanised verification of the Haskell
implementation. It covers the image of the structural FREE syntax.
In particular we do not quantify over arbitrary Haskell functions
stored in `K`. No additives, recursion or equations on operations are
assumed.

The difficulty is that `E g . E f` hands g a semantic value. It never
quotes f. We first give a substitution operation on syntax, then
prove that this intermediate quotation can be inserted, and finally
identify substitution with elimination on nets.

## 1. Substitution with independent calls

Flatten tensor and omit I. Reduce a negation of an empty block to the
empty block and retain every other D as one port. Its argument is
itself a reduced block. For example D (I ⊗ D I) has no ports, whereas
D (D A) has one when A is an atom. The predicate `unitBlock`
recognises the empty block. Here `reflect` produces one row and
every retained `Lam` contains one entry. The extension to several
rows is described in [Additive IsoMix](AdditiveIsoMix.md).
The reduction is by isomorphisms. Given B ≅ I, apply D contravariantly
and then ε to identify D B with I. Transport across an intermediate
object and its inverse cancels in a composite.

Use distinct names for linear input ports. A result consists of an
ordered value tuple and an unordered family of calls. Values are
atomic wires or binders λx.P, where x is a nonempty block and P a
family of calls. A call has a head and an ordered block of values.
Allow a binder as a head temporarily. Every free or bound input
occurs once, as a wire or a head. A call family with no values is a
result of type I. Write ∥ for disjoint union of calls.

Substituting a result (V,P) for a block z in (W,Q) means

    (W[V/z], P ∥ Q[V/z]).

Inserting the calls P once at the outer scope is essential, including
when z has no ports. Substitution is simultaneous and capture avoiding.
Use two reductions modulo α-conversion and the multiset laws.

* **Application.** Replace a call (λx.P)(V) by the family P[V/x]
  in the same scope.
* **Extrusion.** If c does not mention x, remove c from the body
  λx.(P ∥ c) and put it beside the expression containing that binder
  in the immediately enclosing scope. In particular if the binder is
  an argument of h, the call moves beside h. Test for occurrences in
  the whole of c, including under further binders.

Both preserve typing and linearity. For termination order first by
the number of binders, then by the sum of the enclosing binder depths
of calls. Application removes a binder and copies no value. Extrusion
preserves the first measure and strictly decreases the second.

Here are the local peaks, spelling out why early extrusion is safe.

1. Two applications commute by linear substitution. An inner redex
   has exactly one residual, even when it lies in an argument. Freshen
   both bound blocks first.
2. Extrusions at disjoint places commute. If an inner call escapes
   from within an escaping outer call, it still uses none of the
   outer bound block. Move both through the outer binder on the
   inner-first route. On the other route the inner call follows
   the outer one out and can then leave its own binder.
3. When the escaping call itself reduces, each resulting call is
   independent of the crossed block. Move them all, possibly none.
   If a call escapes from the body of the applied binder, substitution
   leaves it unchanged because it uses none of the formal parameters.
   If it escapes from a supplied value, substituting first can put
   that value under further binders. Their variables were freshened
   away from the escaping call, so it can cross each of them to reach
   the original scope. A reduction strictly inside an escaping call
   preserves its free occurrences. All other overlaps commute.

Thus there is a unique normal form N. The reductions are stable
under larger expressions and under substitution of values, after
freshening. For substitution of a whole result, moving a call out of
a supplied value early leaves it at the root. Moving it after insertion
can reach the same root by the fresh-binder argument in case 3. This
also handles several supplied values. Consequently normalising either
operand before substitution or delaying all normalisation gives the
same N. Write S ⋆ R for normalised substitution of R into S.

### Identity and currying

Expand a fresh block x to E(x) componentwise. An atom supplies its
wire, and a consumer k supplies λz.k(E(z)). The empty block supplies
the empty tuple. Two facts follow together by induction on the block.

* Substituting E(x) for x preserves a normal expression. At a head
  this creates (λz.k(E(z)))(V), which gives k(V) by the second fact
  at the smaller argument type.
* Substituting a normal tuple V into E(x) gives V. At a consumer
  component λy.P the expansion becomes λz.(λy.P)(E(z)), which gives
  λz.P[z/y] by the first fact at the smaller type. Any outer calls
  are carried once by result substitution.

Define application of results R : D B and S : B by pooling their
outer calls and applying the sole consumer value to the argument
tuple, followed by N. If B is empty both tuples are empty and only
the pooled calls remain. Write this as R · S. Define abstraction Cx
on a command family by wrapping it in λx and normalising, or leaving
it unchanged at empty x. Then

    (Cx P) · S = P ⋆ S                  (substitution for x only)
    Cx (R · E(x)) = R                   (x fresh for R).

The first follows from application and delayed extrusion. For the
second, outer calls of R escape the fresh binder and the two identity
facts recover its consumer. Both equations include the empty case.

These operations give a syntax model. Associativity is associativity
of simultaneous substitution on disjoint fresh blocks followed by N.
Tensor concatenates tuples and pools calls. Interchange follows by
substitution on disjoint inputs. Coherence maps expand permuted wires.
The two displayed equations give the dialogue bijection, natural in
the context by substitution under a fresh binder. D I and I have the
same empty block, so both unit conversions act as identity in these
coordinates. This also gives evaluation at I.

Conversely interpret a tuple by tensor after a shuffle, a call by
evaluation followed by ε, and a binder by currying after ε⁻¹.
Contract the tensor of the call results by unitors. Symmetric
monoidal coherence makes this independent of their enumeration.
Application is the evaluation equation. Extrusion is naturality of
currying in the context, followed by interchange if the binder is
an argument. In detail, for p : X → I and q : Y ⊗ B → I, both
C(p ∥ q) and p ∥ C(q) are C(q) precomposed with
λ_Y ∘ (p ⊗ id_Y), up to associators. This justifies each reduction
in the free category. Induction over the tuple, call and binder
constructors identifies substitution with precomposition, using
the same naturality under a binder. Thus interpreting the syntax
model back recovers the original structural arrows.

## 2. Why evaluation may bypass quotation

Here is a logical relation on the `Sem` GADT. Work at level d with
the live slots of the enclosing scopes. Allow enlargement by fresh
slots and deeper levels. Compare call lists up to ordering and bound
names. All free supports combined below are disjoint. Relate a
semantic value v of type B to a normal **result** R, written v ~ R.
The extra calls in R account for work latent inside a semantic
consumer.

* `U` relates to the empty result and `V i` to wire i with no calls.
* `P v w` relates to the tensor of the respective related results.
* `K k` at D B relates to R if, at every extension e of the current
  level and for every w ~ S at B, the family returned by `k e w`
  represents R · S. This clause refers to the relation at B only.

For an evaluator output (v,p), add p to the outer calls of the
result related to v. These definitions are monotone under fresh
extension. An already evaluated list contains only its original
free slots, and the consumer clause already quantifies over all
later extensions.

**Reflection and quotation.** By simultaneous induction on B,
`reflect` at fresh slots x relates to E(x), and if v ~ R then
`quote d v` represents R. Units, atoms and pairs are immediate.
For a reflected consumer with a nonempty argument, `invoke` quotes
the supplied argument using induction and places the resulting
calls beside the head. This is E(k) · S by the identity facts.
For an empty argument, `snd (quote n x)` retains precisely the
argument's calls. There is no head. Conversely quotation of a
consumer applies it to reflected fresh arguments, giving R · E(x).
The code for `abstract` implements Cx on this already normal family.
Each escaping call moves out exactly one level. The derived
`Foldable` skips nested bound slots and visits their free occurrences.
The fresh level is closed by `Either` before it can be reused.
The second currying equation now gives R. At width zero `quote`
runs the consumer on the empty reflection without adding a binder.
Sorting at the end merely chooses representatives of multisets.

**Fundamental property.** If an arrow f has syntax interpretation F,
evaluating it on v ~ R yields an output related to F ⋆ R. Prove this
by structural induction on the arrows folded by `direct`.

* Identity and the shuffles preserve the corresponding components.
  Tensor follows by the pair clause and disjointness.
* Composition passes the intermediate value to the next evaluator.
  If the first output is (w,p) with w ~ S, the induction hypothesis
  for the second gives G ⋆ S. Appending p supplies exactly
  G ⋆ (S ∥ p). Associativity gives (G ⋆ F) ⋆ R.
* `applyDual` invokes the consumer, so the relation gives exactly
  application. The returned empty consumer of I has no further
  calls. `dualUnit` invokes a consumer on U, exposing all its calls,
  and `dualUnitInv` supplies the empty consumer.
* For `curryDual`, test the resulting closure at any later level on
  w ~ S. Apply the premise's induction hypothesis to the pair of
  captured and supplied inputs. The code combines the premise's
  immediate calls with those obtained by applying its D I result
  to U. By the first currying equation this is exactly application
  of the abstracted result to S. This proves the consumer clause
  without assuming that testing on fresh variables alone determines
  a Haskell function.

All other structural operations used by this fold are defined in
terms of these. Reflect the original inputs and quote the result.
The identity facts give Q(f) = F and hence Q(g ∘ f) = Q(g) ⋆ Q(f).

## 3. From substitution to graph cuts

For a fixed reduced boundary the only negative units are the result
leaves of negative implications. Identify a negative implication with
a call occurrence and a positive implication with a binder. Join each
negative atom to its use. From the result unit of each call draw a
jump to the body unit of its immediate binder, or to the conclusion
root if there is none. This defines J even on application-free terms
which still admit extrusion.

**Scope lemma.** This linking is correct. Conversely, every correct
linking with these targets reads back to a unique application-free
term modulo renaming and permutation of sibling calls.

To see this, contract the fixed tensor paths and distinguish a port
from its use. A negative tensor fans out to its ports. From each port
onwards there is a unique path. An atom goes to its value position.
A consumer goes through its call's result unit to its assigned scope.
A positive value position leads out through its tuple to the call
taking that tuple or to the conclusion. A body unit passes through
its binder to that binder's value position. These are precisely the
edges of AHH (3.4) for this grammar. In a term the path climbs a
finite syntax tree. A bound port's path must pass through its own
body unit because its use is in that body. These are all three
correctness conditions of Definition 3.8.

Conversely, start at the ordered conclusion and the outer calls.
Read a positive implication by introducing its argument ports and
collecting the calls assigned to its body. Read a call by collecting
the positive values of its domain. Each call has exactly one owner
and each positive position one enclosing tuple or binder position.
A disconnected cycle would violate acyclicity, and every ownership
chain ends at the conclusion. Thus this traversal covers everything
once. The checkpoint condition on paths puts the variable of every
use in scope. Atomic bijectivity and the single head occurrence per
negative implication give linearity. This is the reconstruction
performed by `readNet` before its additional check for normality.

**Maximality lemma.** A jump assigned to a body unit can move to
the implication immediately above that unit exactly if none of the
binder's ports occurs in the call. Indeed that edge bypasses just
that unit. A path from the domain to the jump source exists precisely
when one of those ports is used somewhere in the call subtree. The
move creates no cycle, and bypasses no other binder's checkpoint.
After that step follow the unique outward path to the next body
unit or the conclusion. No intermediate node is a required checkpoint.
This whole sequence implements one extrusion, even if it runs through
an enclosing head and its negative unit. No jump can leave the root.
Conversely a maximal linking has only these scope targets by AHH
Remark 4.4 and the unique outward edge at every other positive node.
Consequently

    max(J(P)) = J(N(P))                 (P application-free).

Here we used uniqueness of maximal extension, AHH Theorem 4.6.
In particular two different normal results cannot encode the same net.

### Eliminate first and maximise once

Let the operands be (V,P) and (W,Q). Keep the two occurrences of B
distinct. Set aside P at the outer scope. This is the permutation
that tensors an independent I-valued component beside the whole cut.
It is valid by interchange and the unitor, even when B is an atom.
Substitute V into W and Q and contract applications, postponing
extrusion. We claim the linking of that application-free result is
exactly the following splice.

1. For a tensor, split the cut into matching component cuts. The
   components occupy disjoint sets of slots. No jump targets a
   tensor inside either operand after the outer calls were set aside.
2. At an atom the outgoing positive occurrence has one incoming
   **axiom** link. Follow the negative occurrence's axiom link to the
   new use. This splices exactly the substitution of a wire.
3. At D T, a supplied λx.R meets its unique head occurrence k(U).
   Contracting it puts R in the scope formerly occupied by k(U),
   and supplies U for x. Thus the cut on T goes **from the caller
   to the binder**, while the cut on I goes from the body to the
   caller. These are the two cuts of the implication rule in (4.4).
   Occurrences inside surviving binders keep their local addresses.
4. For the latter unit cut, redirect every jump into the disappearing
   body unit along the jump out of the disappearing head's unit.
   Zero, one or several such jumps are possible. This is exactly
   splicing an unordered family into the calling scope. At a wholly
   empty intermediate boundary the second operand has no input
   ports, and the first operand's calls have already been set aside.

This is induction on the pair of interacting syntax trees with
pending value substitutions. Equivalently, measure pending cuts by
the multiset of their formula sizes. Each principal step replaces
one by proper subformulas or removes it. To expose a use, descend
through its unique containing component, renaming bound slots.
Other components are unchanged. In the implication case argument
substitution and the redirection of body calls describe the same
application step, including when a formal parameter is itself a
head. This explains why following a chain of leaf splices computes
the same links as doing them successively. Every deleted atomic
or unit leaf has a unique continuation, and the terminating
substitution gives every surviving source its final target.
In particular this construction never chooses an ordering of the
calls directed to the same unit.

These are `cuts` and `splice` in [IsoMixNets.hs](IsoMixNets.hs).
One subtlety is that a jump and a wire may both target the atomic
root of the first operand. The jump goes to the final root while
the wire continues through the cut. The source distinguishes them.
The scope lemma proves correctness before maximisation. Applying
the maximality lemma and §2 proves the displayed claim for this
schedule.

### Why the intermediate maxima in (4.4) agree

A delayed schedule by itself would not justify an implementation
which maximises after *each* step. Here is a separate invariant
that avoids assuming the graphs at intermediate steps are identical.

Use the category of normal expressions of §1 as K. It has a faithful
interpretation in the symmetric monoidal closed category of presheaves
with Day convolution, as in the
[embedding argument](../Duploid.md#why-intuitionistic-multiplicative-linear-logic-with-unit-applies).
This lets us interpret an arbitrary auxiliary implication, even though
K only needs D. Regard each pending cut on T as an additional input
of type T ⊸ T and plug the name of the identity into that input.
Call the resulting arrow the interpretation of the marked net.

This works for the cut convention of AHH Definition 4.10. On forgetting
the mark, the polarity, test edges and correctness criterion are those
of an ordinary negative implication. Hence the ordinary sequentialisation
theorem (3.11) applies. Different sequentialisations give the same
interpretation by Lemma 4.2 and soundness of independent rule
permutations. A permitted simple extension is also an ordinary
simple extension after forgetting marks. Proposition 4.8 therefore
preserves the interpretation, even before plugging the identities.
Forbidding a move onto a cut connector only restricts this argument.

Initially the distinguished input h : B ⊸ B is applied between
the two operands by implication left, as in (4.2). Setting h to
identity gives their composite. For the principal steps one can
check the invariant with the following local replacements for h.
Here u and v name the two new cut inputs.

| Cut type | Replacement |
| --- | --- |
| Atom | Connect the incoming wire to its use |
| I | Pass the unit straight through |
| S ⊗ T | λ(s,t). (u s, v t) |
| T ⊸ I | λk. λt. v (k (u t)) |

For the last two rows expand the identity at the compound formula
by its introduction and elimination rules. In the tensor row the
two component uses are exactly the two new cuts. In the implication
row the argument enters u before k, and k's result enters v. These
are the domain reversal and result connection in (4.4). Substituting
identities for u and v gives the old identity by the tensor and
function η equations. In the leaf rows this is identity elimination,
with the incoming weakenings on a unit following its use. If a
jump targeted a deleted positive connective, its unit rule can be
carried on the adjacent premise of the expansion. Moving that rule
across the principal rule is the independent unit permutation of
§4.1. In categorical terms, a component p : X → I beside a map
can be carried on either tensor leg by interchange and symmetry of
the unit, or past abstraction by the naturality equation in §1.
Thus the incidental placement of these jumps does not affect the
invariant. This argument uses the principal rewiring in (4.4),
not a claim that arbitrary redirection preserves meaning.

Every step therefore preserves the interpreted composite. At the end,
a maximal cut-free net reads back by the scope and maximality lemmas.
Its interpretation is the image of that very normal expression in
presheaves. To see this, derive the values by atomic identity, unit
right, tensor right and implication right, recursively deriving each
body at its own scope. Attach a sibling call by deriving its argument
on the first premise of implication left. On the second premise
introduce the head's result unit by unit left on the derivation of
the rest of the scope. Its jump therefore targets exactly that
scope's conclusion. Repeat in any sibling order and regroup inputs
by tensor left. This derives J and interprets each call by evaluation
and each binder by currying, exactly as in §1.
Faithfulness now forces the readback
to be the composite in K. Injectivity of J gives the same final
linking as the delayed schedule. This closes the claim without
assuming that the syntax of two temporary cut graphs agrees.

## 4. Executable cross-check

The routine test takes all pairs of composable maximal linkings on
one atom label with at most eight atom and negation nodes across
the three reduced forests. `compile` reconstructs typed FREE arrows
by splitting the inputs according to graph reachability. It shares
[`Layout`](Layout.hs) and the typed routing witnesses with the
dialogue games. The test checks the two individual readbacks first,
then compares the evaluator on their composite with the graph splice.
It checks raw correctness and tries **every** legal order of final
jump extensions. It does not enumerate all interleavings of principal
cuts and extensions. The argument above covers that distinction.

There are 655 pairs at this bound. A separate run through nine nodes
checked 2,650 pairs. Additional cases require an actual extension
after a cut, compose both endomorphisms of a triple negation in every
combination, and pass a computation through a zero-width consumer.
The finite checks are regression tests for the proof, not its basis.
