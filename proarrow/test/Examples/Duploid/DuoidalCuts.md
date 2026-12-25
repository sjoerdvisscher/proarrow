# Cuts from a duoidal category

[The executable example](DuoidalCuts.hs) uses endoprofunctors and checks
both bracketings of each cut order on the two-object base below.

## Connection to Poly

The inspiration is Jules Hedges' [Sequents for sequence](https://julesh.com/posts/2026-03-13-sequents-sequence.html)
and Zanzi Mihejevs' suggestion to use System L for the two contexts.
In [Poly](https://julesh.com/posts/2026-06-29-first-look-programming-poly.html),
the inputs combine in parallel and the outputs form an ordered sequence.
For polynomial functors the two units coincide, so the free–forgetful
adjunction below reduces to the identity up to isomorphism.

Here we test the same discipline with endoprofunctors. Day convolution
has unit `DayUnit`, while composition has unit `Id`. Their difference makes
the shifts observable. The example explores that difference without
assuming an embedding of Poly into the endoprofunctor model.

In the executable example, `program` takes two parallel inputs `(z, x)`.
The producer applied to `x` supplies a value at `next` and a residual
computation at `kept`. The consumer uses `(z, a)` to fill `done`.
The output pattern `(done, kept)` puts the consumer's result first.
Changing it to `(kept, done)`, even with the result type adjusted, would
require `SymMonoidal (ENDO k)` at the bind.

### Minimum on Fin

[Fin.hs](Fin.hs) translates Hedges' minimum example using the value side
of this model. It uses Haskell recursion for the fixed point
`Fin = Top :|| (I :&& Fin)`. The two units play different roles.
At `Type`, a terminal profunctor carries no information, while a
`DayUnit a b` supplies one `b` via its arrow from `()`.

The zero branches use `absorb` to consume the remaining inputs. In the
successor branch, both alternatives of `with` must consume both predecessors.
The first projects out the two tensor units and matches them with
`((), ())` in `SMC.do`. The second recurses on the two tails. Replacing
the first alternative with just `unitV` would leave the predecessors unused.

The resulting arrow `Day Fin Fin → Fin` selects the diagonal of a matrix.
Labelling cells by pairs of coordinates makes the expected result the
ordinary zip of the axes. The test checks every pair of dimensions
from zero through six. This example needs neither shift nor cut.

## Assumptions

Use parallel tensor ⊗ with unit I and sequence ▷ with unit J. Assume
duoidal interchange in the direction

    χ : (A ▷ B) ⊗ (C ▷ D) → (A ⊗ C) ▷ (B ⊗ D).

Suppress coherence isomorphisms. Negative cut works with these assumptions
alone. For positive cut we also assume symmetry of ⊗. Neither cut exchanges
outputs. The argument below concerns the laws in
[Cut.hs](../../../src/Proarrow/Category/Monoidal/Cut.hs), including the mixed
order specified in the comment on NegativeAction.

## The two categories

Use the original category for values. Since J is a monoid (η, μ) under ⊗,
take computations to be left J-modules, with **module maps** as arrows.
Write α_B for the action on B. Sequencing lifts to modules by

    J ⊗ (B ▷ Y) ≅ (J ▷ J) ⊗ (B ▷ Y)
      → (J ⊗ B) ▷ (J ⊗ Y) → B ▷ Y.

The arrows are χ and α_B ▷ α_Y. The unit is (J, μ). The module unit
and multiplication laws follow by the unit and parallel associativity
axioms of χ, and the sequence associator and unitors are module maps by
the sequence axioms of χ. This is the left-module part of the construction
used for [duoidal normalisation](https://arxiv.org/abs/1507.08710).
We only lift sequence, so no tensor product over J or coequalizers are needed.

Let U forget the action and F A = (J ⊗ A, μ ⊗ A). Then F ⊣ U.
A command X → U B is an arbitrary value arrow. Its transpose F X → B
is α_B after J ⊗ f, with inverse given by precomposition with η ⊗ X.
Below we omit U. In particular F I ≅ J, even when I and J differ.

## Carrying a parallel input through sequence

Define δ for any values Z, A and module Y by

    Z ⊗ (A ▷ Y) ≅ (Z ▷ J) ⊗ (A ▷ Y)
      → (Z ⊗ A) ▷ (J ⊗ Y) → (Z ⊗ A) ▷ Y.

Use χ followed by identity ▷ α_Y. Write δ_Z when the other indices
are clear. It is natural in Z and A for all arrows and in Y for module
maps. With composition written right to left, the needed identities are

    δ_I = id                        δ_{Z,A,J} = id
    δ_{T ⊗ Z} = δ_T (T ⊗ δ_Z)
    δ_{Z,A,W ▷ Y} = (δ_{Z,A,W} ▷ Y) δ_{Z,A ▷ W,Y}
    α_{B ▷ Y} = (α_B ▷ Y) δ_{J,B,Y}.

For the first unit use the parallel unit axiom of χ and α_Y (η ⊗ Y) = id.
For the second use the sequence right unit axiom with μ. For parallel
composition, reassociate χ twice. The two copies of J acting on Y then
combine by α_Y (J ⊗ α_Y) = α_Y (μ ⊗ Y). For sequence composition expand
α_{W ▷ Y} and reassociate χ in the sequence direction. The last identity
is the definition of the lifted action.

## Both cuts

For f : X → B ▷ Y and g : Z ⊗ B → W, negative cut is

    N(f,g) = (g ▷ Y) δ_Z (Z ⊗ f).

For f : X → F A ▷ Y and g : Z ⊗ A → W, positive cut is

    P(f,g) = N(f, extend_Z(g))
    extend_Z(g) : Z ⊗ J ⊗ A → W
    extend_Z(g) = α_W (J ⊗ g) (swap_{Z,J} ⊗ A).

The swap is entirely on the value side. Put the action on Z ⊗ B by
moving J past Z and acting on B. Then Z ⊗ F A is free on Z ⊗ A, and
extend_Z(g) is the unique module map restricting to g along Z ⊗ η ⊗ A.

Naturality in the four external ports follows from naturality of δ and
swap, and preservation of the action by the map out of W. With Z = I
and Y = J the cuts reduce to ordinary composition with g and with its
transpose respectively. Negative identities use the two unit laws of δ.
The positive left identity uses restriction of the extension to generators.
The positive right identity uses extend_I(η ⊗ A) = id on F A and δ_I.

## Reassociating three commands

For f : X → B ▷ Y, g : Z ⊗ B → D ▷ W and h : T ⊗ D → R, both
bracketings of two negative cuts reduce to

    (h ▷ W ▷ Y) (δ_{T,D,W} ▷ Y) ((T ⊗ g) ▷ Y)
      δ_{T ⊗ Z,B,Y} (T ⊗ Z ⊗ f).

For the left bracketing expand δ over W ▷ Y, move g through δ by
naturality, and combine the two parallel inputs. The right bracketing
gives this expression directly. Replacing h by its extension proves
negative followed by positive as well.

For two positive cuts take B = F A, D = F C and put h' = extend_T(h).
We need the following map to preserve the J-action through T

    K = (h' ▷ W) δ_{T,D,W} : T ⊗ (D ▷ W) → R ▷ W.

Expand α_{D ▷ W} using the last δ identity. Moving α_D through δ_T
and combining parallel inputs gives

    K (T ⊗ α_{D ▷ W}) = (h' (T ⊗ α_D) ▷ W) δ_{T ⊗ J,D,W}.

Since h' is a module map, replace h' (T ⊗ α_D) by
α_R (J ⊗ h') (swap_{T,J} ⊗ D). Move the swap through δ by naturality
in its first argument. Expand δ_{J ⊗ T} and recover

    α_{R ▷ W} (J ⊗ K) (swap_{T,J} ⊗ (D ▷ W)).

Consequently K (T ⊗ extend_Z(g)) is a module map and restricts to
K (T ⊗ g) on the generators. By uniqueness it equals the extension
of that composite at T ⊗ Z. This is exactly the missing step after
negative associativity. No compatibility of χ with a sequence swap
was used.

## Why the other mixed order can fail

Take endoprofunctors on a discrete two-object category with objects 0,1,
tensor max and unit 0. Parallel is Day and sequence is profunctor
composition. I = DayUnit is supported only at (0,0), whereas J = Id
is supported at both diagonal entries. The action Day Id B → B is
precisely left tensor strength. F A = Day Id A.

Use empty residual contexts and the three commands

    f : J → F I      inverse right Day unitor
    g : I → J        η
    h : J → J + J    choose left at 0 and right at 1.

The tag h is natural since the base is discrete. It is a legal command.
It fails to preserve strength since acting by 1 moves the 0 entry to 1
while preserving its tag.

    N(P(f,g),h) = h
    P(f,N(g,h)) = extend_I(h η) f

The first sees both entries because the transpose of η is the identity.
The second only sees h at 0 before extending, so it always chooses left.
At 1 these give opposite answers. This also explains why using SUBCAT
requires a law on computation arrows. Allowing h as a computation arrow
would invalidate the free–forgetful bijection and positive naturality.

The two `SMC.do` programs differ only in the order of the binds. The
first bind encloses the remainder of the block, so it selects the
**outer** cut. Both programs are well typed.

| Program | First bind | Bracketing | Tags at 0 and 1 |
|---|---|---|---|
| `tagAfter` | `consume` | N(P(f,g),h) | left, right |
| `tagBefore` | `produce` | P(f,N(g,h)) | left, left |
