# Homotopy colimits without CF6: telescopes

This note plans a construction of homotopy colimits in a cofibration category
that satisfies CF1–CF5 but not necessarily CF6. CF6 is the axiom on countable
sequences of cofibrations. The construction replaces the sequential colimits
that CF6 provides with mapping telescopes, which CF5 and pushouts can build.

Status (2026-11-30): this is a plan with one main open step. §§1–5 are either
standard or reduce to finite-height Reedy theory that the library already
proves without CF6. §6 isolates the single statement that is not yet proved,
the **constant telescope lemma**. Lean work has begun with the zigzag category
and the telescope colimits; see §8.

The source is Rădulescu-Banu, *Cofibrations in Homotopy Theory*,
math/0610009v4, §§9.3–9.6. In the paper, CF1–CF6 are assumed throughout
Chapter 9.

## 1. Where the paper uses CF6

The paper builds $\operatorname{L\,colim}_u$ for $u\colon D_1\to D_2$ from the
direct resolution $p_t\colon\Delta'D\to D$ (§9.5). The key functor is

$$
\operatorname{colim}_{p_t}\colon M^{\Delta'D}_{\mathrm{res,rcof}}\longrightarrow M^{D},
\qquad
(\operatorname{colim}_{p_t}X)_d=\operatorname{colim}_{(p_t\downarrow d)}X ,
$$

which Prop. 9.5.7 shows is a cofibrant approximation. Thm. 9.6.3 then gets
both the derived functor and the adjunction $\operatorname{L\,colim}_u\dashv
\operatorname{ho}u^*$ from it, using Thm. 6.2.2 and Thm. 5.8.3.

$\Delta'D$ always has objects of every degree, since the string
$d\xrightarrow{1}d\xrightarrow{1}\cdots\xrightarrow{1}d$ is allowed. The same
holds for $(p_t\downarrow d)\cong\Delta'(D\downarrow d)$ (Lemma 9.5.1). The
colimit of a Reedy cofibrant diagram over a direct category of unbounded degree
is the sequential colimit of its degree truncations (Thm. 9.3.5). **This is
the only place CF6 enters.** The library already reflects this:
`reedyCofibrant_colimit_bounded`, `reedyCofibration_colimMap_bounded`,
`reedyCofibrant_colimMap_weakEquivalence_bounded` and
`reedy_factorization_bounded` need only CF1–CF4 together with
`CoproductCofibrationAxiom` (CF5(1)) and, for weak equivalences,
`TrivialCoproductAxiom` (CF5(2)).

## 2. No single finite-height replacement

One might look for a direct category $E$ of finite height $h$ and a homotopy
final $\pi\colon E\to D$. In general there is none. The nondegenerate simplices
of $N(E)$ are chains of nonidentity arrows, and their length is at most $h$. So
$BE$ has dimension at most $h$. Homotopy finality gives $BE\simeq BD$ (Quillen's
Theorem A). For $D=B(\mathbb Z/2)$ we have $BD=\mathbb{RP}^\infty$, whose
$\mathbb F_2$-cohomology is nonzero in every degree. The same obstruction for
filtered replacements is recorded in
[the replacement survey](direct-and-filtered-replacements.md).

Such an $E$ does exist in special cases: $D$ direct of finite height ($E=D$),
finite-dimensional posets (nondegenerate chains), and $\omega$ (the zigzag
below). For a general $D$, finitely many layers are glued with one telescope
instead.

## 3. The zigzag and the telescope

Let $Z$ be the poset

$$
a_0\to b_0\leftarrow a_1\to b_1\leftarrow a_2\to\cdots ,
$$

with $\deg a_n=0$ and $\deg b_n=1$. Let $\pi\colon Z\to\omega$ send
$a_n\mapsto n$ and $b_n\mapsto n+1$. A $Z$-diagram $P$ is Reedy cofibrant when
each $P(a_n)$ is cofibrant and each $P(a_n)\sqcup P(a_{n+1})\to P(b_n)$ is a
cofibration. Its colimit is the single pushout

$$
\begin{array}{ccc}
\coprod_n\bigl(P(a_n)\sqcup P(a_{n+1})\bigr) & \rightarrowtail & \coprod_n P(b_n)\\
\big\downarrow & & \big\downarrow\\
\coprod_n P(a_n) & \longrightarrow & \operatorname{Tel}(P)
\end{array}
$$

The top map is a cofibration by CF5(1), and the pushout exists by CF3. For a
sequence $Y_0\to Y_1\to\cdots$ of maps between cofibrant objects, factor
$(f_n,1)\colon Y_n\sqcup Y_{n+1}\to Y_{n+1}$ as a cofibration followed by a
weak equivalence $\operatorname{Cyl}_n\to Y_{n+1}$. The resulting diagram
$P(a_n)=Y_n$, $P(b_n)=\operatorname{Cyl}_n$ is a Reedy cofibrant replacement
of $\pi^*Y$, and $\operatorname{Tel}(Y):=\operatorname{colim}_Z P$. The maps
$f_n$ need not be cofibrations.

Using CF1–CF5 only, the following finite facts hold.

- **T1 (homotopy invariance).** $\operatorname{colim}_Z$ sends Reedy cofibrations
  to cofibrations, and levelwise weak equivalences between Reedy cofibrant
  diagrams to weak equivalences. $Z$ has degrees below 2, so this is the
  bounded theory of §1.
- **T0 (choice independence).** Call a map $\varphi\colon P\to Q$ of Reedy
  cofibrant $Z$-diagrams a *lift* of $f\colon G\to G'$ if there are levelwise
  weak equivalences $r\colon P\to G$ and $s\colon Q\to G'$ with
  $\varphi s=rf$. For two lifts of the same $f$, the maps
  $\operatorname{colim}\varphi$ are weak equivalences together. Proof: first
  replace the targets. Factor both lifts as Reedy cofibrations, take their
  pushout, and factor its map to $G'$; T1 and 2-out-of-3 finish. To replace the
  sources, map both into a common presentation of $G$, built from their
  coproduct by one factorization.
- **T2 (shift lemma).** For a sequence $Y$ of cofibrant objects, every lift of
  the structure maps $\Phi\colon\pi^*Y\to\pi^*(Y[1])$ induces a weak
  equivalence $\operatorname{Tel}(Y)\to\operatorname{Tel}(Y[1])$. By T0 it is
  enough to exhibit one lift. Choose cylinders $C_n$ for $\Phi_n$ and $I_n$ for
  $1_{Y_n}$, and set
  - $P(a_n)=Y_n$ and $P(b_n)=D_n=C_n\cup_{Y_{n+1}}I_{n+1}$, a presentation of $Y$;
  - $R(a_n)=C_n$ and $R(b_n)=E_n=C_n\cup I_{n+1}\cup C_{n+1}$, a presentation of $Y[1]$.

  Both are pushouts of $Y_{n+1}\sqcup Y_{n+1}\rightarrowtail I_{n+1}$ along maps out of
  coproducts, so their latching maps are cofibrations by CF3. The lift
  $P\to R$ (the left end $Y_n\to C_n$, and $D_n\to E_n$) regroups the same
  pieces, and its colimit is an *isomorphism*. A second pushout presentation
  $E_n=D_n\cup_{Y_{n+1}}C_{n+1}$, from pasting, gives both the weak equivalence
  $E_n\to Y_{n+2}$ and the inverse map.

  The subsequence and interleaving statements sketched in an earlier version of
  this note are not needed, and have not been formalized.
- **Tail inclusion.** $\operatorname{Tel}(Y[1])\to\operatorname{Tel}(Y)$ is a
  weak equivalence. It is the pushout of the trivial cofibration
  $Y_1\rightarrowtail\operatorname{Cyl}_0$.

T0 and T2 are formalized (§8).

## 4. The telescoped resolution $\tilde E$

Let $\tilde E\subset\Delta'D\times Z$ be the full subcategory on the pairs
$(\sigma,z)$ with $\deg\sigma\le\pi(z)$. Equivalently, it is the Grothendieck
construction of $z\mapsto\Delta'D^{\le\pi(z)}$. Let
$q=p_t\circ\mathrm{pr}_1\colon\tilde E\to D$. A $\tilde E$-diagram is
*restricted* if it inverts the arrows in the fibres of $q$. These include the
zigzag arrows $(\sigma,a_n)\to(\sigma,b_n)\leftarrow(\sigma,a_{n+1})$.

| | Property | Status |
|---|---|---|
| P1 | $\tilde E$ is direct, and its latching categories are finite (faces of $\sigma$ times at most three objects of $Z$). So Reedy factorizations need only pushouts. | routine |
| P2 | **Tameness.** For Reedy cofibrant $W$, $\operatorname{colim}_{\tilde E}W$ exists and is the telescope of the truncated colimits $\operatorname{colim}_{\Delta'D^{\le n}}W$. It preserves cofibrations, weak equivalences between Reedy cofibrant diagrams, and pushouts. | the Fubini–Reedy step is the left Kan extension along $\pi\colon\tilde E\to Z$: its comma categories $\pi^{-1}(Z_{\le z})$ have bounded degree, so 9.4.3(1)(a) holds with CF5 alone and $\operatorname{Lan}_\pi W$ is a Reedy cofibrant zigzag with the same colimit. Done for any direct $E$ (`Telescoped.exists_colimit`, `cofibration_colimMap`, `weakEquivalence_colimMap`); pushouts follow from colimits commuting with colimits |
| P3 | Each $(q\downarrow d)$ maps to $Z$ with comma categories of bounded degree, so it is tame like $T(E)$; restriction to $(q\downarrow d)$ preserves Reedy cofibrancy (`isReedyCofibrant_comma`). No isomorphism $(q\downarrow d)\cong T(\Delta'(D\downarrow d))$ is needed. | done |
| P4 | **Key step.** For restricted Reedy cofibrant $X$, the map $X_{((d),a_0)}\to\operatorname{colim}_{(q\downarrow d)}X$ is a weak equivalence. | done, assuming T3c (§6; `ResolutionKeyStep.lean`) |

## 5. Canonicity, universal property and adjunction

**Canonicity** needs only CF1–CF4 plus the finite facts. There are three steps:
$q^*$, then a Reedy replacement on $\tilde E$ (no colimit needed, since every
latching category is finite), then $\operatorname{colim}_{\tilde E}$. Each step
is a strict functor that preserves weak equivalences on its domain. The
replacements enter only through quasi-inverses of the equivalences induced by
the cofibrant approximations (Thm. 5.5.1). So

$$
\mathbb L\operatorname{colim}_D:=\operatorname{ho}(\operatorname{colim}_{\tilde E})\circ s\circ\operatorname{ho}(q^*)
\colon \operatorname{ho}M^D\to\operatorname{ho}M
$$

is well defined up to unique natural isomorphism.

**Universal property and adjunction.** Given P4, rerun the paper with
$(\tilde E,q)$ in place of $(\Delta'D,p_t)$:

1. **Prop. 9.5.4′(a),(b)** follow from P4 as in
   `ResolutionColimitEquivalences.lean` (done, `TelescopedResolutionEquivalences.lean`).
   One extra step is needed. A map of restricted diagrams that is a weak
   equivalence at every $((d),a_0)$ is one everywhere: first along the
   column $z\mapsto((d),z)$, by 2-out-of-3 along the zigzag, then along the
   last vertex $((x_n),z)\to(x,z)$, which lies over an identity.
2. **Thm. 9.5.5′** gives the pointwise structure on $M^D$, with CF4 obtained
   from $\operatorname{colim}_q$ (done, `TelescopedPointwiseStructure.lean`,
   CF5 pointwise in `PointwiseCoproductAxioms.lean`;
   Reedy factorizations on $\tilde E$ come from `reedy_factorization_small`,
   which uses CF5 but not CF6). It satisfies CF1–CF5.
3. **Prop. 9.5.7′ (done,** `TelescopedApproximation.lean`**).** On cofibrant
   restricted Reedy $\tilde E$-diagrams, $\operatorname{colim}_q$ is a cofibrant
   approximation of the pointwise structure on $M^D$:
   - CFA1 holds by Thm. 9.4.2(1)(b) for $q$, and the left Kan extension of an
     initial diagram is initial;
   - CFA2 holds by 9.5.4′(b);
   - CFA3 holds because colimits commute with pointwise pushouts;
   - CFA4: factor the adjoint $A\to q^*B$ of $\operatorname{colim}_qA\to B$ as
     a Reedy cofibration $A\to Z$ followed by a levelwise weak equivalence; the
     adjoint $\operatorname{colim}_qZ\to B$ is a weak equivalence by 9.5.4′(a).

   The Reedy structure on $\tilde E$-diagrams comes from CF5 alone
   (`ReedyPrecofibrationCF5.lean`): Reedy cofibrations are pointwise because
   latching categories have bounded degree. Restricted diagrams are closed in
   it, by the gluing lemma and 2-out-of-3.
4. **Lemma 9.6.2′(1)(a) (done,** `RelativeColimitDiagrams.lean`,
   `TelescopedColimitDiagrams.lean`**).** The diagrams $X$ with
   $\operatorname{colim}^uX$ existing, with pointwise weak equivalences and the
   cofibrations $f$ such that $f$ and $\operatorname{colim}^uf$ are pointwise
   cofibrations, satisfy CF1–CF4. Pushouts: the pushout of
   $\operatorname{colim}^u$ of a cofibration is $\operatorname{colim}^u$ of the
   pushout, by the universal property of left Kan extensions (no pointwise
   computation is needed). CF4 goes through $\tilde E_1$, using
   $\operatorname{colim}^u\operatorname{colim}_q\cong\operatorname{colim}_{uq}$
   (Prop. 4.3.3(2)) and Thm. 9.4.2′ for $uq$.
5. **Universal property (done,** `TelescopedColimitApproximation.lean`,
   `HomotopyColimitExistence.lean`**).** Lemma 9.6.2′(1)(b): $\operatorname{colim}_q$
   into $M^{D_1}_{\operatorname{colim}u}$ is a cofibrant approximation (its CFA
   axioms reduce to those of 9.5.7′). Since
   $\operatorname{colim}^u\operatorname{colim}_q\cong\operatorname{colim}_{uq}$
   preserves weak equivalences between Reedy cofibrant diagrams, Thm. 6.2.2
   gives the total left derived functor of
   $\operatorname{colim}^u\colon M^{D_1}_{\operatorname{colim}u}\to M^{D_2}$.
   Lemma 9.6.2′(1)(c): the inclusion
   $M^{D_1}_{\operatorname{colim}u}\to M^{D_1}$ induces an equivalence of
   homotopy categories, because $\operatorname{colim}_q$ into either category
   is a cofibrant approximation. Cor. 4.3.4 then gives the homotopy colimit of
   Def. 9.6.1 (`exists_homotopyColimit`). In mathlib's terminology it is a
   *right* Kan extension; the paper's Def. 4.3.1 swaps the names.
6. **Adjunction (done,** `PartialAdjunction.lean`, `HomotopyColimitAdjunction.lean`**).**
   Thm. 5.8.3 is formalized in the case $t_2=1$ (`partialAdjunction`). The
   paper's left cleavage along $t_1$ is replaced by resolution fractions: with
   chosen resolutions $p_X\colon t_1P(X)\to X$, the resolution functor of
   $v_1$ lifts to $\mathbf V_1\colon\operatorname{ho}M_1\to\operatorname{ho}M_2$.
   The unit at $X$ is $\zeta(1)\circ p_X^{-1}$, and the counit at $B$ is
   $\zeta^{-1}(p_{v_2B})$. Applied to $t_1=\operatorname{colim}_q$,
   $v_1=\operatorname{colim}^u\operatorname{colim}_q$, $v_2=u^*$ and $\zeta$
   the universal property of $\operatorname{colim}^u$, it gives a functor
   $\mathbb L\operatorname{colim}^u$ extending
   $\operatorname{colim}^u\operatorname{colim}_q$ with
   $\mathbb L\operatorname{colim}^u\dashv\operatorname{ho}u^*$
   (`exists_homotopyColimit_adjunction`), on the constructed localizations.
   This left adjoint is the homotopy colimit of Def. 9.6.1
   (`HomotopyColimitIdentification.lean`): with $\varepsilon_X$ given by
   $\operatorname{colim}^u$ of the resolution
   $\operatorname{colim}_qP(X)\to X$, it is a left derived functor of
   $\operatorname{colim}^u$ along $M^{D_1}_{\operatorname{colim}u}\to
   \operatorname{ho}M^{D_1}$. $\varepsilon$ is invertible on
   $\operatorname{colim}_q$-images, because $\operatorname{colim}^u$ inverts
   weak equivalences between them, and mathlib's criterion for derivability
   structures applies. **Theorem 9.6.3′** (`homotopyColimit_exists_and_adjoint`):
   assuming CF1–CF5, T3c and 2-out-of-6, homotopy colimits exist along every
   functor of small categories and $\mathbb L\operatorname{colim}^u\dashv
   \operatorname{ho}u^*$.

## 6. The constant telescope lemma (T3c)

**Why Lemma K′ does not apply directly.** Lemma K′
(`weakEquivalence_colimit_ι_of_weakContraction`) uses the contraction
$A=$ "append $d$" of $(p_t\downarrow d)$, with
$\mathrm{id}\Rightarrow A\Leftarrow c_e$. $A$ raises degree by one. In a direct
category of finite height, any $\alpha\colon\mathrm{id}\Rightarrow A$ must be
the identity on top-degree objects. So no finite-height truncation, and no
$\tilde E$, carries such a contraction. In $Z$ itself, every natural
transformation out of the identity is the identity.

**Lemma K up to shift.** Write $C=(p_t\downarrow d)$, $C_n=C^{\le n}$ and
$Y_n=\operatorname{colim}_{C_n}X$ for a Reedy cofibrant $X$ on $C$. Reedy
factorizations on $C$ need no colimits, so Steps 1–2 of Lemma K are unchanged,
producing $q\colon Q\to c(X_e)$ and $(a,b)\colon X\sqcup Q\rightarrowtail W$.
Step 3 produces maps $\rho_n\colon W_n\to Y_{n+1}$, using $A(C_n)\subset
C_{n+1}$. They satisfy

$$
\rho_n a_n=\Phi^Y_n,\qquad \rho_n b_n=\iota_e\,\kappa_n ,
$$

so the identities hold only *up to one shift*. On telescopes,
$\operatorname{Tel}(\rho)\operatorname{Tel}(a)=\operatorname{Tel}(\Phi^Y)$ is a
weak equivalence by the shift lemma (T2), and T1 handles $a$ and $b$. In Step
5, the 2-out-of-6 argument needs to compare $\operatorname{Tel}(c X_e)$ with
$X_e$:

> **Constant telescope lemma (T3c).** For a cofibrant $A$, the inclusion
> $A\to\operatorname{Tel}(cA)$ of the telescope of the constant sequence
> $A\xrightarrow{1}A\xrightarrow{1}\cdots$ is a weak equivalence. Equivalently,
> the fold map $\operatorname{Tel}(cA)\to A$ is.

**The truncated colimits are not homotopically constant.** One might hope to
avoid telescopes because each $Y_n\to Y_{n+1}$ is a weak equivalence. It is
not. Take $D=*$ and $X$ a replacement of the constant diagram on
$\Delta'(*)=\Delta_{\mathrm{inj}}$. Then $Y_n$ models $A\otimes$ (the
$n$-skeleton of the fat point), whose chain complex is
$\mathbb Z\xleftarrow{0}\mathbb Z\xleftarrow{1}\mathbb Z\xleftarrow{0}\cdots$.
For odd $n$ it has an extra class in degree $n$. So the telescope is genuinely
needed.

**What is known about T3c.**

- Under CF6 it is immediate. $\operatorname{Tel}(cA)$ is the colimit of the
  finite telescopes $C_n$, and each $C_n\to C_{n+1}$ is the pushout of the
  trivial cofibration $A\rightarrowtail\operatorname{Cyl}_n$. CF6(2) applies.
- It does **not** follow from finite manipulations. T1, T2 and the gluing
  lemma reduce every telescope statement used above to T3c, but leave T3c
  itself invariant: shifting a constant sequence gives the same sequence. The
  comparison map to the strict colimit $A$ of the identity zigzag is not
  covered by the gluing lemma, because the fold
  $\coprod(A\sqcup A)\to\coprod A$ is not a cofibration. Extending to the cone
  $Z^{\triangleleft}$ (where Lemma K applies) fails too, because restriction
  to $Z$ destroys Reedy cofibrancy.
- **Evidence that it holds.** In an additive category with countable sums,
  $0\to\bigoplus A\xrightarrow{1-s}\bigoplus A\xrightarrow{\Sigma}A\to0$ is
  split exact, with the retraction defined summandwise by finite sums
  ($e_n\mapsto-(e_0+\dots+e_{n-1})$). It uses only the universal property of
  the sum (an Eilenberg swindle). In $\infty$-categories, pushouts and
  countable coproducts generate all countable colimits (Lurie, *HTT* §4.4.2),
  and a colimit of a diagram inverting all edges over a weakly contractible
  index is its value. Transferring this to ABC categories would go through
  Szumiło's frames and the Kapulkin–Szumiło comparison, and would need checking.
- **Candidate direct proof: a homotopy swindle.** Build a homotopy from
  $\mathrm{id}_{\operatorname{Tel}}$ to (inclusion)$\circ$(fold), piece by
  piece. On piece $n$, use the concatenated cylinder
  $L_n=\operatorname{Cyl}_0\cup_A\cdots\cup_A\operatorname{Cyl}_{n-1}$ as a
  path from level $n$ to level $0$. The required fillers on the pieces
  $\operatorname{Cyl}_n$ have boundary loops of the degenerate form
  $L_{n+1}\ast L_{n+1}^{-1}$. Extensions are made after replacing the target
  by one pushout along a sum of trivial cofibrations, which is trivial by
  CF5(2). Making the fillers strict is the part not yet worked out.

**Two out of six: work in the saturated structure.** Step 5 of Lemma K uses
`weakEquivalence_of_twoOutOfSix`, which the library proves through saturation
of $W$ (Thm. 7.2.3), and that proof uses CF6. This is not a real obstruction.
By Thm. 7.2.8(1) (Cisinski), $(M,\bar W,\mathrm{Cof})$ is a CF1–CF5 cofibration
category whenever $(M,W,\mathrm{Cof})$ is. Its weak equivalences $\bar W$
satisfy 2-out-of-6, since they are the maps inverted in $\operatorname{ho}M$,
and $\operatorname{ho}(M,\bar W)=\operatorname{ho}(M,W)$. So the whole
construction runs in the saturated structure. This requires three things:

1. The CF5 half of 7.2.8(1): `saturated_coproductCofibrationAxiom` and
   `saturated_trivialCoproductAxiom` (done). CF5(1) is immediate; CF5(2)
   follows from Lemma 7.2.1 (`isIso_map_iff`) applied summandwise.
2. Assume T3c for $\bar W$, i.e. `ConstantTelescopeAxiom (Saturated M)`. CF6
   still implies it, since under CF6 $W=\bar W$ (Thm. 7.2.3). Whether T3c for $W$
   implies T3c for $\bar W$ is not known here.
3. The construction yields homotopy colimits on
   $\operatorname{ho}(M^D,\bar W^D)$. To identify this with
   $\operatorname{ho}(M^D,W^D)$, pointwise $\bar W$-maps must be invertible in
   $\operatorname{ho}(M^D,W^D)$: the conservation property, Thm. 9.7.1. For
   direct $D$, the paper's induction on degree with Lemma 7.2.1 should need no
   CF6. For general $D$ it goes through the resolution (Thm. 9.5.8), and must
   be redone with $\tilde E$. Alternatively, state the results for
   $D\mapsto\operatorname{ho}(M^D,\bar W^D)$.

**Status of P4 (2026-11-30).** The contraction $A$ ("append $d$") does not
extend to $(q\downarrow d)\cong T(C)$, $C=(p_t\downarrow d)$, even up to shift.
An object $(\sigma,b_n)$ with $\deg\sigma=n+1$ admits no arrow to any
$(A\sigma,z)$, because $b_n$ is maximal in $Z$. More generally, any
transformation-based contraction of a telescope would need joins in $Z$, which
the zigzag lacks. The shift lemma's explicit regrouping is the only available
infinite sliding. The route below therefore reduces P4 to strict sequences
over $C$, where $A$ *is* an endofunctor.

1. **Deformation lemma (done,** `DeformationColimits.lean`**).** Let $F'\subset F$
   be open in a bounded direct $F$, with $G\colon F\to F$, $H\colon F\to F'$,
   $H|_{F'}\cong1$, and $1\Rightarrow G\Leftarrow\iota H$. If a Reedy cofibrant
   $Y$ inverts both transformations, then
   $\operatorname{colim}_{F'}Y\to\operatorname{colim}_FY$ is a weak
   equivalence. It uses CF5 and 2-out-of-6, but not CF6. Lemma K is the case
   $F'=\{e\}$.
2. **T3c implies T3 for all homotopically constant zigzags (done,** `ZigzagHomotopicallyConstant.lean`**).** A homotopically
   constant Reedy cofibrant zigzag $P$ presents the strict sequence of its
   finite telescopes $C_0\rightarrowtail C_1\rightarrowtail\cdots$ (built by
   pushouts, as in `ZigzagConstantTelescope.lean`, without CF6). The maps
   $C_0\to C_n$ form a levelwise weak equivalence $c(C_0)\to C$, so T0 and
   T3c give that $P(a_0)\to\operatorname{colim}P$ is a weak equivalence.
3. **A base diagram (done,** `TelescopedTerminal.lean`, `TelescopedBase.lean`**).** For a restricted Reedy cofibrant $X$ on $T(C)$, the left
   Kan extension $\bar X=\operatorname{Lan}_{\mathrm{pr}}X$ along
   $\mathrm{pr}\colon T(C)\to C$ exists and is Reedy cofibrant. The comma
   categories $(\mathrm{pr}\downarrow c)$ have degree at most $\deg c+1$, so
   the bounded 9.4.3 applies. The unit $X\to\mathrm{pr}^*\bar X$ is a levelwise
   weak equivalence: deform $(\mathrm{pr}\downarrow c)$ onto $\{c\}\times$(a
   tail of $Z$) using the terminal object of $C/c$ (step 1), then apply step 2
   to the tail.
4. **Sequence presentation (done,** `TelescopedSequence.lean`**).** $\operatorname{Lan}_\pi X$ presents the strict
   sequence $Y_n=\operatorname{colim}_{C^{\le n}}\bar X$ (with cofibrations
   $Y_n\rightarrowtail Y_{n+1}$). At $a_n$ this is homotopy invariance over
   $C^{\le n}$; at $b_n$ the right leg is a weak equivalence by step 1,
   deforming the sieve below $b_n$ onto the column over $a_{n+1}$.
5. **Lemma K′ up to shift, on strict sequences (done,** `ZigzagTelescopicWE.lean`, `ContractionSequences.lean`**).** On $C$, factor $\bar X\alpha$
   (no colimit is needed). The truncated colimits give maps of strict
   sequences $a\colon Y\to W'$, $\rho\colon W'\to Y[1]$, $b$ and $\kappa$, with
   $\rho a=\Phi^Y$ and $\rho b=\iota_e\kappa$. Telescope maps of strict sequences
   are defined through lifts and are independent of them (T0). The shift
   lemma, T1 and T3c, with 2-out-of-6 in the saturated structure, finish the
   proof.
6. **Transport (done,** `TelescopedComma.lean`, `ResolutionKeyStep.lean`**)** along the isomorphism of categories
   $(q\downarrow d)\cong T((p_t\downarrow d))$, which preserves degrees, so
   Reedy cofibrancy transfers.

**Assembly on $T(C)$ (done,** `TelescopedKeyStep.lean`**).** The column
$z\mapsto X(e,z)$ is an open embedding $Z\to T(C)$, so it is a Reedy
cofibrant zigzag, and it is homotopically constant. The units
$X(e,z)\to(\operatorname{Lan}_\pi X)(z)$ and $X(e,z)\to\bar X e$ form a lift
(in the sense of T0) of the inclusion of the constant sequence at $\bar X e$
into $Y$, which is a telescopic weak equivalence by step 5. So the column and
$\operatorname{Lan}_\pi X$ have weakly equivalent telescopes, and T3 for the
column gives that $X(e,a_0)\to\operatorname{colim}X$ is a weak equivalence.
The hypotheses on $\bar X$ (it inverts $A\alpha$, $A\beta$, $\alpha_e$ and
$\alpha_{Ae}$) are those of step 5.

**Transport to $(q\downarrow d)$ (done).** For any direct $E$ and
$p\colon E\to D$, the comma category $(q\downarrow d)$ of
$q=p\circ\mathrm{pr}$ is isomorphic to $T((p\downarrow d))$, with degrees
taken from $E$ (`TelescopedComma.lean`). Suppose $(p\downarrow d)$ has a
contraction $(A,\alpha,\beta)$ onto $e$ of degree $0$, with
$\deg Ax\le\deg x+1$, such that $e$ and every $Ax$ have invertible structure
maps. Then the four maps $A\alpha_x$, $A\beta_x$, $\alpha_e$, $\alpha_{Ae}$ lie
over isomorphisms of $D$. If $X$ inverts the arrows over isomorphisms of $D$,
the base of the transported diagram inverts them (by the base unit and
2-out-of-3), and the assembly applies. For $E=\Delta'D$ and $p=p_t$, the
paper's "append $d$" contraction has these properties: it adds one vertex, and
$A x$ ends at $d$ with identity structure map (`ResolutionKeyStep.lean`). This
proves P4, assuming T3c and 2-out-of-6 in the saturated structure, without
CF6.

**Recommended formal route.** State T3c as a named hypothesis
(`ConstantTelescopeAxiom`), prove that CF6 implies it, and develop §§4–5
relative to it. The main theorem then reads "CF1–CF5 and T3c imply homotopy
colimits for all small diagrams", and the investigation of CF1–CF5 ⇒ T3c
proceeds separately.

## 6A. A proof of T3c from CF1–CF5 (formalized)

This section proves T3c in the saturated structure, using CF1–CF5 only. It is
formalized in `ExtensionUpToWeakEquivalence.lean` (Lemma E, CF5 gluing) and
`ConstantTelescopeProof.lean` (the rest); `HomotopyColimitsCF5.lean` discharges
every hypothesis of Thm. 9.6.3′ in the saturated structure. The weak equivalences are
assumed saturated: a map is a weak equivalence iff it becomes invertible in
$\operatorname{ho}M$. All objects below are cofibrant.

### 6A.1 Reduction to the standard telescope

Fix a cofibrant $A$ and a cylinder $A\sqcup A\rightarrowtail C\xrightarrow{p}A$
with ends $i_0,i_1$. Both ends are trivial cofibrations. The *standard
telescope* is the Reedy cofibrant zigzag $S=S(A,C)$ with $S(a_n)=A$,
$S(b_n)=C$, $S(a_n\to b_n)=i_0$ and $S(a_{n+1}\to b_n)=i_1$. Write
$T=\operatorname{colim}S$, with legs $\iota_n\colon A\to T$ and
$c_n\colon C\to T$, and $\nabla\colon T\to A$ for the map induced by
$S\to\operatorname{const}A$ ($\mathrm{id}$ at $a_n$, $p$ at $b_n$). Then
$\nabla\iota_0=1_A$.

**Claim.** $\nabla$ is a weak equivalence.

*Reduction of T3c to the claim.* Let $P$ be Reedy cofibrant with a levelwise
weak equivalence $r\colon P\to\operatorname{const}A$. Factor
$P\sqcup S\to\operatorname{const}A$ as a Reedy cofibration
$P\sqcup S\rightarrowtail Q$ followed by a levelwise weak equivalence
$Q\to\operatorname{const}A$ (bounded Reedy theory, CF5). Then $P\to Q$ and
$S\to Q$ are levelwise weak equivalences between Reedy cofibrant zigzags, so
they induce weak equivalences of colimits (bounded Reedy theory, no T3c). The
three maps $\operatorname{colim}P,\operatorname{colim}Q,\operatorname{colim}S\to
A$ are compatible, so 2-out-of-3 transfers the claim from $S$ to $P$.

*Reduction of the claim.* Since $\nabla\iota_0=1$, $\gamma(\iota_0)$ is a split
monomorphism in $\operatorname{ho}M$. It is enough to show
$\gamma(\iota_0\nabla)=1_T$: then $\gamma(\iota_0)$ and $\gamma(\nabla)$ are
inverse, and $\nabla$ is a weak equivalence by saturation. The two maps
$g=1_T$ and $g'=\iota_0\nabla$ satisfy, at every level,

$$
g\iota_n=\iota_n,\quad gc_n=c_n,\qquad g'\iota_n=\iota_0,\quad g'c_n=\iota_0p .
$$

### 6A.2 Two finite lemmas

**Lemma F (finite telescopes).** Let $C^{(m)}$ be $m\ge1$ copies of $C$ glued end
to end along copies of $A$, in any orientations. Its two ends give
$A\sqcup A\rightarrowtail C^{(m)}$, and the map $q\colon C^{(m)}\to A$, equal to
$p$ on each piece, is a weak equivalence. So $C^{(m)}$ is a cylinder of $A$.

*Proof.* Induction on $m$. Gluing one more copy of $C$ along an end is a
pushout of the trivial cofibration $i_0$ or $i_1$, hence a trivial cofibration;
2-out-of-3 with $q$. $\square$

**Lemma E (extension up to weak equivalence).** Let
$j\colon L\rightarrowtail K$ be a cofibration of cofibrant objects and
$k\colon L\to B$. If $\gamma(k)=\varphi\,\gamma(j)$ for some
$\varphi\colon K\to B$ in $\operatorname{ho}M$, then there are a trivial
cofibration $t\colon B\rightarrowtail B'$ and a map $\bar k\colon K\to B'$ with
$\bar kj=tk$.

*Proof.* Assume $B$ cofibrant (the case needed below). First, any map
$X\to B$ in $\operatorname{ho}M$ out of a cofibrant $X$ has the form
$\gamma(t)^{-1}\gamma(f)$ with $t\colon B\rightarrowtail B_1$ a *trivial
cofibration*. Start from a fraction $\gamma(s)^{-1}\gamma(f_0)$ with $s$ a weak
equivalence. Factor $(s,f_0)\colon B\sqcup X\to B'$ as a cofibration
$B\sqcup X\rightarrowtail B_1$ followed by a weak equivalence $w$. Then
$t\colon B\rightarrowtail B_1$ is a cofibration, a weak equivalence by
2-out-of-3, and $\gamma(t)^{-1}\gamma(f)=\gamma(s)^{-1}\gamma(f_0)$, where
$f\colon X\to B_1$ is the other component. Equally, a left homotopy after a
weak equivalence can be moved to a left homotopy after a trivial cofibration.

Now write $\varphi=\gamma(s)^{-1}\gamma(k_1)$ with $k_1\colon K\to B_1$ and
$s\colon B\rightarrowtail B_1$ a trivial cofibration. Then
$\gamma(sk)=\gamma(k_1j)$, so after a further trivial cofibration $s'$ the maps
$s'sk$ and $s'k_1j$ are left homotopic through some cylinder $Z$ of $L$. Factor $(K\sqcup K)\cup_{L\sqcup L}Z\to K$ as a
cofibration $\rightarrowtail Z_K$ followed by a weak equivalence. This gives a
cylinder of $K$ restricting to $Z$, and $K\cup_{L}Z\rightarrowtail Z_K$ (gluing
at the end carrying $s'k_1$) is a trivial cofibration by the gluing lemma.
Push the target out along it to extend the homotopy to $Z_K$. Its other end is
$\bar k$. Every target change is a trivial cofibration ($s$, $s'$, and a pushout
of a trivial cofibration), so the composite $t$ is one. $\square$

Neither lemma uses CF5 or CF6.

### 6A.3 A cylinder of $T$ adapted to $g$ and $g'$

Left homotopies through a cylinder of $T$ give equalities in
$\operatorname{ho}M$. Choose a cylinder of the *zigzag* $S$, level by level, as
follows.

* At $a_n$, take the long cylinder $C^{(n+1)}$ (Lemma F) and the strict
  homotopy

  $$
  K_n=\bar c_{n-1}\cdots\bar c_0\,(\iota_0p)\colon C^{(n+1)}\to T ,
  $$

  meaning: the reversed segments $c_{n-1},\dots,c_0$ followed by one constant
  piece. It runs from $\iota_n=g\iota_n$ to $\iota_0=g'\iota_n$. It is a
  strict map: the pieces agree at the gluing points.

* At $b_n$, the relative latching object of $S\sqcup S\to\operatorname{Cyl}S$
  is the *square boundary*

  $$
  \partial_n=(C\sqcup C)\cup_{(A\sqcup A)\sqcup(A\sqcup A)}\bigl(C^{(n+1)}\sqcup C^{(n+2)}\bigr),
  $$

  with bottom and top the two copies of $S(b_n)=C$, and sides the cylinders at
  $a_n$ and $a_{n+1}$. Its latching map $\lambda\colon\partial_n\to C$ is the
  identity on bottom and top, $i_0q$ on the left side, and $i_1q$ on the right
  side. Factor $\lambda$ as a cofibration $j_n\colon\partial_n\rightarrowtail
  E_n$ followed by a weak equivalence $\varepsilon_n\colon E_n\to C$ (CF4).

This is a Reedy cofibration $S\sqcup S\rightarrowtail\operatorname{Cyl}S$
followed by a levelwise weak equivalence $\operatorname{Cyl}S\to S$, whose
composite is the fold. Hence $C_T=\operatorname{colim}\operatorname{Cyl}S$ is a
cylinder of $T$: $T\sqcup T\rightarrowtail C_T$ is a cofibration and
$C_T\to T$ is a weak equivalence (bounded Reedy theory, no T3c).

### 6A.4 The fillers

To define a homotopy $H\colon C_T\to T''$ from $tg$ to $tg'$, give $tK_n$ at
$a_n$ and, at $b_n$, an extension $F_n\colon E_n\to T''$ of the map
$k_n\colon\partial_n\to T$ given by

$$
\text{bottom: }c_n,\qquad\text{top: }\iota_0p,\qquad\text{left: }K_n,\qquad
\text{right: }K_{n+1}.
$$

These agree at the four corners: $\iota_n$, $\iota_{n+1}$, $\iota_0$, $\iota_0$.

**Key observation: the loop factors through a finite telescope.** Let
$Y_n=C^{(n+2)}$ be the domain of $K_{n+1}$, with $q\colon Y_n\to A$ the weak
equivalence of Lemma F. Define a strict map $\kappa_n\colon\partial_n\to Y_n$:

* right side $\mapsto$ the identity of $Y_n$;
* left side $\mapsto$ the inclusion of the last $n+1$ pieces
  $\bar c_{n-1}\cdots\bar c_0(\iota_0p)$;
* bottom $\mapsto$ the first piece (the reversed $c_n$), with its ends matched;
* top $\mapsto$ the constant map $C\xrightarrow{p}A\xrightarrow{e}Y_n$ at the far
  end $e$ of $Y_n$.

The corners match, so $\kappa_n$ is well defined. By construction

$$
k_n=K_{n+1}\kappa_n,\qquad q\kappa_n=p\,\varepsilon_n\,j_n
$$

(both sides of the second identity are $p$ on every piece). Since $q$ is
invertible in $\operatorname{ho}M$,

$$
\gamma(k_n)=\gamma(K_{n+1})\,\gamma(q)^{-1}\gamma(q\kappa_n)
=\bigl[\gamma(K_{n+1})\gamma(q)^{-1}\gamma(p\varepsilon_n)\bigr]\gamma(j_n).
$$

So $\gamma(k_n)$ factors through $\gamma(j_n)$. Lemma E gives a trivial
cofibration $t_n\colon T\rightarrowtail T_n$ and $F_n\colon E_n\to T_n$ with
$F_nj_n=t_nk_n$.

No 2-cells and no groupoid laws are needed. Topologically, the boundary loop
of the square lies in a tree (a long interval) times $A$, which is
contractible over $A$. Choosing the vertex homotopies as long cylinders makes
this visible strictly, through $\kappa_n$.

### 6A.5 Gluing with CF5

The fillers are independent of each other. By CF5,
$\coprod_nt_n\colon\coprod_nT\rightarrowtail\coprod_nT_n$ is a trivial
cofibration. Its pushout along the fold $\coprod_nT\to T$ is a trivial
cofibration $t\colon T\rightarrowtail T''$, with maps $u_n\colon T_n\to T''$
and $u_nt_n=t$. Define $H\colon C_T\to T''$ by $tK_n$ at $a_n$ and $u_nF_n$ at
$b_n$. These agree on the sides, because $u_nF_n$ restricts to
$u_nt_nK_n=tK_n$ and $u_nt_nK_{n+1}=tK_{n+1}$. The ends of $H$ are $tg$ and
$tg'$. So $\gamma(t)=\gamma(tg)=\gamma(tg')$, and therefore
$\gamma(\iota_0\nabla)=1$. This proves the claim, and with it T3c. $\square$

### 6A.6 Axioms used

| Step | Axioms |
|---|---|
| Lemma F, Lemma E, the fillers $F_n$ | CF1–CF4 |
| Reedy factorizations and colimits over $Z$ | CF1–CF4, CF5(1) (bounded Reedy theory) |
| Gluing all fillers in one target | CF5(1), CF5(2) |
| $\gamma(\iota_0\nabla)=1\Rightarrow\nabla\in W$ | saturation |

No sequential colimit is formed. The only infinite construction is one
pushout along a countable coproduct. The naive inductive construction (extend
the homotopy one segment at a time) would change the target infinitely often
in sequence, which is exactly what CF6 provides. Defining all vertex homotopies
at once, as long cylinders, removes the dependence between steps.

### 6A.7 Lean plan

1. Lemma F (finite telescopes of cylinders), by induction with the gluing
   lemma.
2. Lemma E, from the fraction and left-homotopy criteria for cofibrant sources
   (`AmbientHomotopyFractions`, `CofibrantApproximationHomotopy`) and a
   relative cylinder.
3. Countable target gluing via CF5.
4. The standard telescope, the zigzag $\operatorname{Cyl}S$ built from
   $C^{(n+1)}$ and $E_n$, the maps $K_n$ and $\kappa_n$, and the homotopy $H$.
5. The reduction of `ConstantTelescopeAxiom` to the standard telescope.

Then `ConstantTelescopeAxiom M` holds for every saturated precofibration
category with CF5, and the hypothesis `hT` can be discharged throughout.

## 6B. Conservation for direct diagrams (formalized)

Let $M$ satisfy CF1–CF5 and let $D$ be a small direct category. Theorem 9.7.1
then holds for $(M, W)$ itself: a map $f\colon A\to B$ of $D$-diagrams with every
$f_d$ invertible in $\operatorname{ho}M$ is invertible in $\operatorname{ho}(M^D)$,
where $M^D$ has the pointwise weak equivalences. Neither 2-out-of-6 nor saturation
of $W$ is assumed. For general $D$ the same conclusion would need T3c for $W$, not
only for $\overline W$; it is known under 2-out-of-6.

**Key step (Lemma 7.2.1 for Reedy diagrams).** Let $f\colon X\to Y$ be a map of
Reedy cofibrant diagrams with every $f_d\in\overline W$. Then there is a Reedy
cofibration $a\colon Y\to Z$ with $f a$ a pointwise weak equivalence.

Construct $Z$ and $a$ by induction on degree. At a new object $d$, with $Z$ and
$a$ already defined below $d$:

1. $L_d(fa)\colon L_dX\to L_dZ$ is a weak equivalence (bounded Reedy colimits,
   Thm. 9.3.5(1)(c)).
2. $L_d(f)$ lies in $\overline W$ (the same theorem in the saturated structure).
   So $\varphi = L_d(a)$ lies in $\overline W$ by 2-out-of-3.
3. Let $Q = Y_d\sqcup_{L_dY}L_dZ$. The map $\mathrm{inl}\colon Y_d\to Q$ is the
   cobase change of $\varphi$ along the cofibration $L_dY\to Y_d$, between cofibrant
   objects, so it lies in $\overline W$. Hence $f_d\,\mathrm{inl}\in\overline W$.
4. By Lemma 7.2.1 there is a cofibration $k\colon Q\to Z_d$ with
   $f_d\,\mathrm{inl}\,k\in W$. Set $a_d=\mathrm{inl}\,k$. The relative latching
   map of $a$ at $d$ is $k$, a cofibration.

The layers are glued as in the Reedy factorization (Thm. 9.2.4(1)(a)), using only
CF5.

**Conservation.** Replace $A$ by a Reedy cofibrant $A'\to A$ and factor
$A'\to A\to B$ as a Reedy cofibration $a\colon A'\to B'$ followed by a pointwise
weak equivalence. Then every $a_d\in\overline W$. Apply the key step to $a$ to get
$b$ with $ab\in W$, and then to $b$ to get $c$ with $bc\in W$. In
$\operatorname{ho}(M^D)$ the map $b$ has a left and a right inverse, so it is
invertible. Then $a$ is invertible, and so is $f$.

**Consequence: Thm. 9.6.3′ for $(M, W)$ and direct diagrams.** For direct $D$,
conservation says that $\gamma_W\colon M^D\to\operatorname{ho}_W(M^D)$ inverts the
pointwise $\overline W$. So it is also a localization at the pointwise
$\overline W$, and $\operatorname{ho}_W(M^D)\simeq\operatorname{ho}_{\overline W}(M^D)$
compatibly with the localization functors and with $u^*$. Transporting the
saturated-structure theorem across these equivalences gives, for any
$u\colon D_1\to D_2$ between small direct categories, the homotopy colimit along
$u$ for $(M, W)$ itself: it is a Kan extension in the sense of Def. 9.6.1 and is
left adjoint to $\operatorname{ho}u^*$.

## 7. Differences from the paper

- The paper assumes CF1–CF6 and uses $\Delta'D$. This development assumes only
  CF1–CF5 and uses $\tilde E$. The results hold in the saturated structure, where
  T3c and 2-out-of-6 are theorems (§6A); the diagram categories carry the pointwise
  saturated weak equivalences.
- Homotopy colimits along $u$ are characterized by the adjunction with
  $\operatorname{ho}u^*$ and by Def. 9.6.1 on
  $M^{D_1}_{\operatorname{colim}u}$. Without CF6 the latter subcategory can be
  smaller, but the proof of 9.6.3 is unchanged.
- Conservation (Thm. 9.7.1) is proved for $(M, W)$ itself when $D$ is direct
  (§6B), and for every $D$ under 2-out-of-6. Consequently Thm. 9.6.3′ holds for
  $(M, W)$ itself along functors between direct categories.
- The pointwise structure on $M^D$ (Thm. 9.5.5) is obtained without CF6,
  satisfying CF1–CF5.
- The key step uses Lemma K′ up to shift, not the paper's initial-object
  argument, which fails (see [the resolution note](semisimplicial-resolution.md)).
- In P4 as formalized, $X$ inverts the arrows over isomorphisms of $D$, not
  only the arrows over identities (the fibres of $q$). Reedy replacements of
  $q^*F$ have this property, which is the case needed in 9.5.4′.

## 8. Lean status

| Item | Lean | Status |
|---|---|---|
| Zigzag $Z$, degree, $\pi\colon Z\to\omega$ | `Zigzag.lean` | done |
| T1 for $Z$ (existence, cofibrancy, homotopy invariance, CF1–CF5) | `Zigzag.lean` | done |
| T3c as a hypothesis (`ConstantTelescopeAxiom`), and CF6 ⇒ T3c | `ZigzagConstantTelescope.lean` | done |
| CF1–CF5 + saturation ⇒ T3c (§6A) | `ExtensionUpToWeakEquivalence.lean`, `ConstantTelescopeProof.lean` | done |
| Thm. 9.6.3′ from CF1–CF5 alone (saturated structure) | `HomotopyColimitsCF5.lean` | done |
| Cor. 9.6.4′ (composition of homotopy colimits) | `HomotopyColimitComposition.lean` | done |
| 2-out-of-6 ⇒ W saturated; Thm. 9.6.3′ and conservation (Thm. 9.7.1) for (C, W) under 2-out-of-6 | `TwoOutOfSixSaturation.lean` | done |
| Conservation (Thm. 9.7.1) for direct D without 2-out-of-6 (§6B) | `ConservationDirect.lean` | done |
| Thm. 9.6.3′ for (M, W) and direct D₁, D₂, from CF1–CF5 (§6B) | `HomotopyColimitsDirect.lean` | done |
| CF6 ⇒ T3 for homotopically constant zigzags | `ZigzagConstantTelescope.lean` | done |
| `P (a n) ⟶ P (b n)` is a cofibration for Reedy cofibrant `P` | `ZigzagConstantTelescope.lean` | done |
| T0 (choice independence) | `ZigzagChoice.lean` | done |
| T2 (shift lemma) | `ZigzagShift.lean` | done |
| Reedy CF3 for bounded degree without CF6 | `ReedyBoundedPointwise.lean`, `ReedySmallStructure.lean` | done |
| Tail inclusion | | planned (if needed) |
| CF5 for the saturated structure (rest of Thm. 7.2.8(1)) | `SaturatedStructure.lean` | done |
| Conservation (Thm. 9.7.1) without CF6 | | planned |
| Bounded 9.4.1(1)(b) (relative colimit maps, complement bounded) | `ReedyBoundedRelative.lean` | done |
| Bounded 9.4.2(1)(a)–(c), 9.4.3(1)(a)–(b) (comma categories of bounded degree) | `ReedyBoundedKan.lean` | done |
| Telescope $T(E)$ of a direct $E$: direct; $\pi\colon T(E)\to Z$ has bounded commas | `TelescopedResolution.lean` | done |
| P2 (existence): colimits of Reedy cofibrant $T(E)$-diagrams exist, are cofibrant, and are the telescope of $\operatorname{Lan}_\pi$ | `TelescopedResolution.lean` | done |
| P2 (maps): colim over $T(E)$ sends Reedy cofibrations to cofibrations and levelwise weak equivalences of Reedy cofibrant diagrams to weak equivalences | `TelescopedResolution.lean` | done |
| Tameness for any $\pi\colon Q\to Z$ with bounded commas (`TameOverZigzag`) | `TelescopedResolution.lean` | done |
| P3: each $(q\downarrow d)$ is tame, hence 9.4.2(1)(a)–(c) for $q\colon T(E)\to E\to D$ | `TelescopedResolution.lean` | done |
| $\tilde E=T(\Delta'D)$, $q$, and 9.4.2(1)(a)–(c) for it | `ResolutionTelescope.lean` | done |
| Deformation lemma (generalized Lemma K, CF6-free) | `DeformationColimits.lean` | done |
| T3c ⇒ T3 (homotopically constant zigzags) | `ZigzagHomotopicallyConstant.lean` | done |
| Restriction along open embeddings (isomorphisms of categories, zigzag shifts) preserves Reedy structures | `ReedyEmbedding.lean` | done |
| Tail lemmas: shift comparison, and T3 for eventually constant zigzags | `ZigzagTails.lean` | done |
| Deformation lemma for open embeddings; Kan maps as comma colimit maps | `DeformationColimits.lean` | done |
| Right legs of telescopes of restricted diagrams are weak equivalences | `TelescopedRightLegs.lean` | done |
| Telescopes over a terminal object; the base diagram $\operatorname{Lan}_{\mathrm{pr}}X$ and its unit (step 3) | `TelescopedTerminal.lean`, `TelescopedBase.lean` | done |
| The telescope presents the strict sequence $Y_n=\operatorname{colim}_{E^{\le n}}\bar X$ (step 4) | `TelescopedSequence.lean` | done |
| Telescopic weak equivalences: closure under composition, 2-out-of-3, 2-out-of-6, shift | `ZigzagTelescopicWE.lean` | done |
| Lemma K and K′ up to shift on sequences of truncated colimits (step 5) | `ContractionSequences.lean` | done |
| P4 on $T(C)$ (assembly of steps 3–5) | `TelescopedKeyStep.lean` | done |
| P4 (step 6: transport to $(q\downarrow d)$, the $\Delta'$ contraction) | `TelescopedComma.lean`, `ResolutionKeyStep.lean` | done |
| 9.5.4′(a),(b), and P4 as a unit of $\operatorname{Lan}_q$ | `TelescopedResolutionEquivalences.lean` | done |
| 9.5.5′ (CF1–CF5) | `TelescopedPointwiseStructure.lean`, `PointwiseCoproductAxioms.lean` | done |
| 9.5.7′ (with the CF5 Reedy structure on $\tilde E$-diagrams) | `ReedyPrecofibrationCF5.lean`, `TelescopedApproximation.lean` | done |
| 9.6.2′(1)(a) | `RelativeColimitDiagrams.lean`, `TelescopedColimitDiagrams.lean` | done |
| 9.6.2′(1)(b),(c), 9.6.3′ existence (Def. 9.6.1) | `TelescopedColimitApproximation.lean`, `HomotopyColimitExistence.lean` | done |
| Thm. 5.8.3 ($t_2=1$), 9.6.3′ adjunction | `PartialAdjunction.lean`, `HomotopyColimitAdjunction.lean` | done |
| 9.6.3′ (Def. 9.6.1 Kan extension and adjunction, same functor) | `HomotopyColimitIdentification.lean` | done |

## References

- Rădulescu-Banu, *Cofibrations in Homotopy Theory*, math/0610009v4, §§9.3–9.6.
- Cisinski, *Catégories dérivables*, Bull. SMF 138 (2010): derivators on finite
  direct categories (§2.1) from cofibration categories without infinite
  colimits.
- Szumiło, *Homotopy theory of cofibration categories*, HHA 18 (2016), and
  *Frames in cofibration categories*, AGT 17 (2017) §3: finite homotopy
  colimits via stabilizing degree filtrations; κ-cocompleteness there
  includes sequential colimits (C6).
- Lurie, *Higher Topos Theory*, §4.4.2.
