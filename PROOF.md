# Three cases of the binary linear $`[73,8,34]`$ problem

**Theorem.** Let $`C\leq\mathbb F_2^{73}`$ be a binary linear code of dimension $`8`$, with all weights even and minimum distance at least $`34`$. Suppose that $`C`$ contains a flag $`V_1<V_2<V_3<V_4=U`$, with $`\dim V_i=i`$ and support sizes $`34,51,60,65`$. The *outer coordinates* are the eight coordinates outside $`\operatorname{supp}(U)`$. Write $`w(x)`$ for Hamming weight and $`\delta(C)`$ for the number of words of weight divisible by $`4`$, including zero. If $`\delta(C)=144`$ and no word has exactly three ones on the outer coordinates, such a code cannot exist.

The flag is a hypothesis, and the theorem concerns these three cases only. It is [`Binary73.ThreeCells.excludes_flag_cell`][lean-top] in [the published Lean development][rev]. The Lean links in this document point to commit `e9c5871`, whose Lean sources are unchanged by the addition of this document and its README link. We use the flag to identify the three possibilities for $`U`$ and bound the outer weights. The heavy-word lemma then gives projectivity, which fixes the eight outer column labels. The remaining argument treats type A by restrictions to groups of five coordinates and types B and C by finite column models.

The algebra below explains the reductions. Where a statement is supplied by a Lean lemma or a finite check, the text states its input and conclusion. The checks and all the subsidiary Lean arguments are not reproduced as hand proofs. The proof has yet to receive an expert human review.

## 1. What the flag gives

Each of the 65 coordinates of $`\operatorname{supp}(U)`$ is 1 on eight words of $`U`$. For $`u\ne0`$ write $`w(u)=34+2t(u)`$, and set $`t(0)=0`$. Thus $`\sum_{u\in U}t(u)=(520-15\cdot34)/2=5`$. For $`\lambda\ne0`$ in the dual space $`U^\vee`$, let $`m_\lambda`$ count the coordinates whose restriction to $`U`$ is $`\lambda`$. Character orthogonality gives

~~~math
  8m_\lambda=\sum_{\lambda(u)=1}w(u)-\sum_{\lambda(u)=0}w(u),
  \qquad m_\lambda=3+\tfrac12\sum_{\lambda(u)=1}t(u).
~~~

Integrality implies that the words with odd $`t(u)`$ sum to zero. In particular, there cannot be exactly one. The remaining partitions of $`5`$ are $`3+1+1`$, $`2+1+1+1`$, and $`1+1+1+1+1`$.

| Type | Nonzero weights in $`U`$ (with multiplicities) |
|---|---|
| A | $`34^{12},36^2,40^1`$ |
| B | $`34^{11},36^3,38^1`$ |
| C | $`34^{10},36^5`$ |

This is [`Binary73.ThreeCells.types_of_flag`][lean-types]. We use the quadratic form $`q(x)=w(x)/2\bmod 2`$ and its polar form $`\beta(x,y)=x\cdot y`$. Put $`R_C=\operatorname{rad}(\beta|_C)`$. The character sum is $`G=\sum_{x\in C}(-1)^{q(x)}=32`$. Squaring and grouping by $`x+y`$ gives $`G^2=256\sum_{r\in R_C}(-1)^{q(r)}`$. The restriction of $`q`$ to $`R_C`$ is linear, so it must vanish and $`\dim R_C=2`$. See [`Binary73.TypeBC.qrad`][lean-qrad] and [`Binary73.TypeBC.card_rad`][lean-cardrad].

Set $`V_0=0`$ and let $`b_i(x)`$ be the weight off $`\operatorname{supp}(V_i)`$. If $`a\in V_{i+1}\setminus V_i`$ and $`x\notin V_{i+1}`$, then $`x`$ and $`x+a`$ are outside $`V_i`$. On the $`|\operatorname{supp}(V_{i+1})\setminus\operatorname{supp}(V_i)|`$ new coordinates exactly one of them is 1. On the remaining outer coordinates they agree. Thus $`b_i(x)+b_i(x+a)`$ is the support increment plus $`2b_{i+1}(x)`$. The increments $`34,17,9,5`$ give the successive lower bounds $`34,17,9,5,3`$. The hypothesis raises the last bound to $`4`$ for every word outside $`U`$. A zero column would be outer, in which case the total number of outer ones across $`C`$ would be at most $`7\cdot128=896`$. There are 240 words outside $`U`$, contributing at least $`240\cdot4=960`$. Thus there is no zero column. See [`Binary73.TypeBC.Bridge.outer_ge4`][lean-outerge] and [`Binary73.ThreeCells.full_of_parentCore`][lean-full].

## 2. Projectivity and the outer labels

**Heavy-word lemma.** A projective even binary linear $`[71,7]`$ code of minimum distance at least $`34`$ with a word of weight $`34`$ has a word of weight at least $`62`$. Here projective means that the generator columns are nonzero and distinct.

Represent the columns by 71 points of $`\mathbb F_2^7`$ and suppose every weight is at most $`60`$. Slice on the character of weight $`34`$. On the 37-point zero slice $`S\subseteq\mathbb F_2^6`$, every nonzero character has weight at least $`17`$, by adding the weights of its two extensions. One has weight exactly $`17`$, since the Griesmer bound at distance $`18`$ is $`38`$. Hence the vector sum $`\eta`$ of $`S`$ is nonzero. If $`\eta`$ belonged to $`S`$, the five-dimensional space of characters annihilating $`\eta`$ would give a length-36 code of minimum distance at least $`18`$ on $`S\setminus\{\eta\}`$. Its weights would be even and still at least $`17`$, whereas Griesmer requires length at least $`37`$. Thus adjoining $`\eta`$ produces a 38-point set $`T`$ of even minimum character weight at least $`18`$.

The next fact, [`Binary73.Heavy71C.word38`][lean-word38], gives a weight-$`32`$ character on $`T`$. The reduction first slices on a weight-$`18`$ character, and then on a character of weight $`9`$ in the zero slice (both weights follow from the Griesmer bound). The four resulting slices in $`\mathbb F_2^4`$ have sizes $`11,9,9,9`$. For each nonzero tail character, the sum over the four choices of leading bits of the weight inequalities is $`4h+2\cdot27\ge4\cdot18`$, where $`h`$ is the weight on the 11-point slice. Thus $`h\ge5`$. Every admissible 11-point slice can be carried to one fixed slice by a checked linear map. The remaining checks account for translations of the three 9-point slices and cover their $`15^3=3,375`$ normalized triples. There are zero triples with all nonzero weights at least $`18`$ and no weight-$`32`$ character. See [`Binary73.Heavy71C.norm11`][lean-norm38], [`Binary73.Heavy71C.chkTau_all`][lean-shift38], [`Binary73.Heavy71C.tri_all`][lean-tri38] and [`Binary73.Heavy71C.blocks32R`][lean-back38].

In the cut of $`T`$ on the weight-$`32`$ character, the 1-slice is all of $`\mathbb F_2^5`$ and the 0-slice is a six-point set $`L`$. Let $`X,Y`$ be the corresponding two slices on the original weight-$`34`$ side, so $`|X|+|Y|=34`$. The weight contributions are those from $`L`$, the full slice, $`X`$, and $`Y`$, with the contribution of the added point $`\eta`$ subtracted. The full slice contributes $`16`$ on every nonzero tail character. There are two cases.

- If $`\eta`$ belongs to the 0-slice, remove it from $`L`$. The five remaining points form a basis since every nonzero character hits at least one. Write $`h(y)`$ for the weight on this basis and $`\widehat X,\widehat Y`$ for the Walsh transforms of the indicator functions. The four distance inequalities give $`|\widehat X(y)\pm\widehat Y(y)|\le2(h(y)-1)`$ for $`y\ne0`$. Parseval gives $`|X|^2+|Y|^2\ge1088-444=644`$. The even sizes, their sum 34, and the upper bound 28 on either size force a set of size 4 or 8 among $`X,Y`$ and their complements. Splitting this set by the first coordinate gives two subsets of a 16-point space. The half-mask test leaves eight possibilities, each of size two. No ordered pair of these halves satisfies the combined inequalities. See [`Binary73.Heavy71C.coreA_false`][lean-coreA], [`Binary73.Heavy71C.chkA_all`][lean-halfA] and [`Binary73.Heavy71C.pairA_none`][lean-pairA].
- If $`\eta`$ belongs to the 1-slice, translate $`Y`$ by its tail to absorb the subtraction in the character inequalities. A linear map normalizes $`L`$ to a fixed six-point set. Next translate both $`X`$ and $`Y`$ by the vector sum of $`X`$ in those coordinates. Since $`|X|`$ is odd, the new $`X`$ has sum zero and all its character weights are even. The common translation preserves the inequalities, and the parity constraint transfers the even character weights to $`Y`$. If $`h`$ is now the weight on the six-point set, the pair must satisfy $`|\widehat X+\widehat Y|\le2(h-1)`$ and $`|\widehat X-\widehat Y|\le2(h-2)`$ at nonzero tail characters. The two half-mask scans and their join leave 418 individually admissible sets. Of their 19,710 ordered pairs of total size 34, zero satisfy the joint bounds. See [`Binary73.Heavy71C.final`][lean-red], [`Binary73.Heavy71C.coreB_norm`][lean-normB], [`Binary73.Heavy71C.typeB_false`][lean-typeBheavy], [`Binary73.Heavy71C.join_adm`][lean-joinB] and [`Binary73.Heavy71C.fin_none`][lean-finB].

This proves [`Binary73.Heavy71C.heavy71_proved`][lean-heavy]. The normalization and the mask and character tests are the computational inputs to the lemma.

Now suppose two nonzero columns of $`C`$ agree. Take the words having 00 there and delete the two coordinates. The shortened code $`C_{\mathrm{sh}}`$ is even of length $`71`$, dimension $`7`$, and minimum distance at least $`34`$. Griesmer gives full support and a word of weight $`34`$. If two of its columns agreed, further shortening would give length $`69`$, dimension $`6`$, and minimum distance at least $`34`$, which requires length at least $`70`$. Thus $`C_{\mathrm{sh}}`$ is projective and has a word $`c`$ of weight at least $`62`$. The punctured words having 11 on the deleted pair form a coset $`y+C_{\mathrm{sh}}`$ of minimum weight at least $`32`$. Put $`s_y(x)=71-2w(y+x)`$ for $`x\in C_{\mathrm{sh}}`$. Orthogonality of the column characters gives $`\sum_xs_y(x)=0`$ and $`\sum_xs_y(x)s_y(x+c)=128(71-2w(c))`$. But $`s_y\le7`$, while the sum of $`(7-s_y(x))(7-s_y(x+c))`$ equals $`128(49+71-2w(c))<0`$. This contradiction gives projectivity of $`C`$. See [`Binary73.no_shortened_coset`][lean-short], [`Binary73.no_repeated_nonzero`][lean-parent] and [`Binary73.ThreeCells.projective_of_parentCore`][lean-proj].

In any complement $`Q`$ of $`U`$, let $`b(z)`$ be the outer weight of $`z\in Q`$. The eight outer labels in $`Q^\vee`$ are distinct and nonzero. Counting single columns and pairs gives $`\sum_{z\ne0}b(z)=64`$ and $`\sum_{z\ne0}b(z)^2=288`$. The 15 numbers $`b(z)-4`$ are nonnegative and have sum $`4`$ and sum of squares $`16`$. Exactly one is positive. Call its direction $`e`$. Then $`b(e)=8`$ and all other nonzero directions have outer weight $`4`$. The outer labels are exactly the eight functionals $`p`$ with $`p(e)=1`$. We use $`e`$ both for the direction in $`C/U`$ and for its lift in the chosen complement. Changing a lift by a vector of $`U`$ preserves its outer evaluations. See [`Binary73.TypeBC.Bridge.outer_eps_fr`][lean-outereps] and [`Binary73.TypeBC.Bridge.outer_set`][lean-outerset].

## 3. Type A

For type A the nonzero zeros of $`q|_U`$ are the two weight-$`36`$ words and the weight-$`40`$ word $`v`$. They sum to zero by §1 and, together with zero, form a plane $`K`$ in $`U`$. Translation by $`K`$ preserves $`q|_U`$ because it preserves its zero set. Thus $`K`$ is in the radical, and the induced form on $`U/K`$ is an anisotropic plane, so the radical is exactly $`K`$. The multiplicity formula gives eight five-coordinate groups indexed by $`\lambda(v)=1`$, four groups of size four, and three of size three.

For types A and B, write $`K`$ for the two-dimensional radical of $`q|_U`$. For type A this is the plane just described. For type B it is zero together with the three words of weight 36, as shown in §4. Choose a nondegenerate anisotropic plane $`A_0`$ complementary to $`K`$ in $`U`$. In type B, require $`A_0`$ to contain the weight-38 word. That word lies outside $`K`$ because the three nonzero words of $`K`$ have weight 36. Extend its class to a basis of $`U/K`$ and lift the second basis vector. The two lifts span the desired plane since the quadratic form descends to the anisotropic plane $`U/K`$. Take the complement $`Q`$ inside $`A_0^\perp`$. Indeed, subtracting the unique vector of $`A_0`$ having the same pairings on $`A_0`$ makes each lift orthogonal to $`A_0`$ and leaves its class modulo $`U`$ unchanged. Let $`D`$ be the kernel in $`Q`$ of the map $`z\mapsto\beta(z,-)|_K`$ and put $`s=4-\dim D\le2`$. Then $`D\perp U`$. If $`N`$ is the number of zeros of $`q|_D`$, a coset over $`D`$ contributes 4 or 12 zeros according as $`q(z)=0`$ or 1. A coset outside $`D`$ contributes eight, by translation by a vector in $`K`$ that flips $`q`$. Therefore

~~~math
  144=128+4|D|-8N .
~~~

In particular $`s=2`$ would require $`N=0`$, although $`q(0)=0`$. If $`s=0`$ then $`N=6`$. If $`s=1`$ then $`N=2`$ and we denote the unique nonzero zero in $`D`$ by $`f`$.

**The restrictions on a group.** A *row* in direction $`z\ne0`$ is the list of integers $`k_z(u)\ge0`$ determined by $`w(z+u)=34+2\alpha_z(u)+4k_z(u)`$, where $`\alpha_z(u)=1`$ if $`q(z+u)=0`$ and is 0 otherwise. For a fixed group $`\lambda(v)=1`$, write $`S_\lambda(z)`$ for the number of zero evaluations minus the number of one evaluations among its five coordinates. Its absolute value is $`5,3,1`$ for a constant restriction, a $`1+4`$ split, or a $`2+3`$ split respectively. Summing the row and taking the coefficient at $`\lambda`$ give, with $`\widehat g(\lambda)=\sum_u(-1)^{\lambda(u)}g(u)`$,

~~~math
 \sum_u\alpha_z(u)+2\sum_u k_z(u)=8b(z)-12,\qquad
 \widehat\alpha_z(\lambda)+2\widehat k_z(\lambda)=-4S_\lambda(z).
~~~

For $`z\in D`$, $`\alpha_z`$ is constant on $`K`$-cosets, with sum 4 or 12 and zero coefficient at $`\lambda`$. For $`z\notin D`$, its sum is eight and the coefficient has absolute value at most four. The coefficient is half a quadratic character sum. A linear term that is nonzero on $`K`$ makes this sum vanish. In the other case the anisotropic quotient gives absolute value four for the coefficient. Since $`|\widehat k_z|\le\sum k_z`$, for $`b(z)=4`$ we get $`|S_\lambda(z)|\le4`$, and for $`z\in D`$ with $`q(z)=1`$ we get $`|S_\lambda(z)|\le2`$. Thus a direction of outer weight 4 cannot be constant on a group, and such a direction in $`D`$ with $`q(z)=1`$ cannot split a group $`1+4`$. The corresponding Lean calculation is [`Binary73.Trunk51.row_equations`][lean-rows] and [`Binary73.Trunk51.score_bound`][lean-score].

**A useful consequence of eight $`1+4`$ splits.** Suppose $`z\in D`$ has $`b(z)=4`$, $`q(z)=0`$, and splits all eight groups $`1+4`$. Then $`\sum k_z=8`$ and its eight odd Walsh coefficients (the ones at $`\lambda(v)=1`$) are $`\pm6`$. Form the eight differences $`d`$ between the entries paired by $`u\mapsto u+v`$. Inverting these coefficients shows that each $`d`$ is a multiple of 3. Parseval gives $`\sum d^2=36`$, and $`\sum|d|\le8`$. The only possibility is one entry $`\pm6`$, so some $`k_z(u)\ge6`$. Its word has weight at least $`58`$. At a position of such a large entry the sign of each odd Walsh coefficient is $`(-1)^{\lambda(u)}`$, because all other entries have total at most 2. See [`Binary73.Trunk51.all_minor_heavy`][lean-heavyrow].

**Eliminating the exceptional positions.**

For a group of five coordinates, subtract the evaluation at the first coordinate from the other four. In the resulting four-bit space, the four unit vectors and their sum are the *marked vectors*: a nonzero direction splits the group $`1+4`$ exactly when its image is marked. In the two correlation arguments below write $`a(0)=0`$ and $`a(x)=w(x)-34`$ otherwise.

- If $`s=0`$, $`Q`$ is perpendicular to $`U`$ and its polar form is nondegenerate by $`\dim R_C=2`$. Let $`Z`$ be the five nonzero zeros. Every nontrivial character has sum $`\pm2`$ on the six zeros and therefore takes the value 1 an even number of times on them. This gives $`\sum_{z\in Z}z=0`$. If the group difference map $`Q\to\mathbb F_2^4`$ is injective, the five $`1+4`$ directions are the inverse images of the marked vectors. Their sum is zero, and all belong to $`Z`$ or are $`e`$, so they must be exactly $`Z`$. Otherwise the kernel is $`\langle e\rangle`$ by the restriction on constant directions. A nonzero linear functional on the four-bit space is 1 on either two or four of the marked vectors, so its three-dimensional kernel contains at least one of them. The two lifts of a marked image vector form a pair $`z,z+e`$ in $`Z`$. There can be at most one such pair in $`Z`$, since two distinct pairs sum to zero and would force the fifth vector to be zero. Consequently there are two ordinary directions splitting every group $`1+4`$. The preceding consequence yields distinct words of weight at least $`58`$. Their sum has weight at least $`34`$, but $`w(x)+w(y)+w(x+y)\le146`$. See [`Binary73.Trunk51.frame_or_pair`][lean-framepair] and [`Binary73.Trunk51.s_ne_zero`][lean-snotzero].
- If $`s=1`$ and $`e\notin D`$, the group restriction on $`D`$ into the four-bit difference labels is injective and its image contains at least one marked vector. The only possible $`1+4`$ direction in $`D`$ is $`f`$, so it splits all eight groups in this way. Choose $`c=f+u`$ of weight at least $`58`$ by the previous argument. In each group the evaluation of $`c`$ then has signed sum $`-3`$ by the coefficient equation and the sign at the large entry. For $`z\in D\setminus\{0,f\}`$ the evaluations of the directions being paired (with shift $`c`$) have signed sums $`\pm1`$. Flipping four of five coordinates preserves the fifth sign. The two signed sums must agree because their sum is twice that sign. Thus the two aligned rows have identical odd coefficients, all $`\pm2`$. Their paired differences agree, and the sum of their squares is 4 by Parseval. Since the row entries are nonnegative the sum of their entry-wise products is at least 4. The two sets on which the minimum weight is 36 both have size 12 in 16 positions, so their overlap has size at least 8. Each of the six such cosets contributes at least $`16\cdot4+4\cdot8=96`$ to $`\sum_{x\in C}a(x)a(x+c)`$. All other terms are nonnegative. Column orthogonality gives the global sum $`3960-60w(c)\le480<6\cdot96`$. See [`Binary73.Trunk51.local_pairs`][lean-locpair] and [`Binary73.Trunk51.outside_impossible`][lean-outside]. Appendix B derives the global identity.

**The case $`e=f`$.** Consider the seven-dimensional section $`H=U+D`$ inside $`C`$. A profile records the eight rows over $`D`$, including the $`e`$-row of total increment 24 and the six ordinary rows of increment 4. It also records their possible simultaneous evaluations on the same column groups. For $`x\in H`$, subtract the correlation within $`H`$ from the global correlation to get the remaining contribution

~~~math
  \rho(x)=3960-60w(x)-\sum_{h\in H}a(h)a(h+x)\qquad(x\ne0).
~~~

The restriction of $`\beta(y,-)`$ to $`K`$ for any $`y\notin H`$ has one nonzero kernel direction in $`K`$. To describe it, choose an $`e`$-lift in the row coordinates. The three possibilities for that kernel direction and the bit $`\beta(y,\widetilde e)`$ give six tests of which translations $`d`$ in $`K+\langle\widetilde e\rangle`$ flip $`\beta(y,-)`$. For a translation that flips, the section bound gives $`\rho(x)+\rho(x+d)\ge1024`$ if both words are nonzero. This bound and the passage from physical column groups to profiles are Lean inputs here. For each of the 732 covering records and each of the six choices, the finite check selects positions $`x,x+d`$ with upper bounds whose sum is strictly below 1024. Thus no record can fit. See [`Binary73.Coincident52.LocalProfile`][lean-profile], [`Binary73.Coincident52.physical_fits`][lean-fits], [`Binary73.Coincident52.no_fitting_profile`][lean-noprofile] and [`Binary73.Coincident52.record_count`][lean-record].

**The remaining position.** Now $`e,f\in D`$ are distinct. The difference map on a five-coordinate group can have kernel only zero or $`\langle e\rangle`$. The three group types are **F** if the kernel is zero and $`f`$ splits $`1+4`$, **E** if the kernel is zero and $`e`$ splits $`1+4`$, and **T** if the kernel is $`\langle e\rangle`$ and no direction of $`D`$ splits $`1+4`$. The local finite check in [`Binary73.Trunk51.partition_sites`][lean-partition] ranges over three four-bit labels on a basis of $`D`$ containing $`e,f`$. It rules out any violation of this trichotomy under the preceding restrictions on ordinary directions.

For the resulting counts $`(n_F,n_E,n_T)`$, the $`f`$-row has total increment eight. Regard the $`u`$ positions repeated $`k_f(u)`$ times as an eight-point multiset in $`U`$. Evaluating an affine functional on these points gives a linear map $`\Phi:U^\vee\times\mathbb F_2\to\mathbb F_2^8`$. Write $`r+1`$ for its rank and $`j`$ for the number of unit vectors in its image. The all-ones vector is in the image and is independent of the unit vectors in it, because at most five of the eight unit vectors can lie in the image. Thus $`j\le r\le4`$. Every unit vector in the image has $`2^{4-r}`$ preimages. The odd coefficients of the $`f`$-row, all $`\pm2,\pm6`$, give evaluation parity 1 at every $`\lambda`$ with $`\lambda(v)=1`$. These functionals span the dual, so the sum of the multiset points is $`v`$. A weight-one affine evaluation therefore has such a linear part. Its linear part gives absolute coefficient six, and exactly one of its two affine evaluations has weight one. The coefficient equation identifies those linear parts precisely with F groups. Hence $`n_F=2^{4-r}j`$. See [`Binary73.Trunk51.physical_equation_two`][lean-cut] and [`Binary73.Trunk51.incidence_eq_two`][lean-incidence]. In particular $`n_F`$ is neither 5 nor 7, leaving 39 triples from the 45 triples summing to eight.

Appendix A gives the terminal check for each triple. Their exhaustive dispatch is [`Binary73.TypeACell.close_leaf`][lean-closeA], and substituting the heavy-word lemma gives [`Binary73.Heavy71C.first_cell_unconditional`][lean-first].

## 4. Types B and C

In type B the three weight-$`36`$ words sum to zero. Their plane $`K`$ is the radical of $`q|_U`$, by the same translation argument as in type A. Give a basis of $`K`$ the binary labels 1 and 2 and give the weight-$`38`$ word label 4. Choose the fourth basis vector in $`A_0`$ independent of the weight-38 word, and give it label 8. Here and below the labels encode vectors as binary masks. The multiplicity formula in §1 then determines all the inner group sizes.

- If $`s=0`$, the root computation in §1 gives $`R_C=K`$, so $`Q`$ is nondegenerate and has six zeros. If $`q(e)=0`$, take $`e`$ as the first vector of a hyperbolic plane: given a partner pairing to 1, adding $`e`$ switches the partner's $`q`$ value. If $`q(e)=1`$, a partner of value 1 pairing to 1 exists because there are only six zeros among all 16 points, fewer than the eight points pairing to 1. This gives an anisotropic plane through $`e`$. In each case the zero count forces the other plane to have the opposite type. Choose the anisotropic coordinates first and the hyperbolic coordinates last. The marked label of $`e`$ is 1 or 4 respectively for $`q(e)=1`$ or 0.
- If $`s=1`$, the only zeros on $`D`$ are $`0,f`$. Translation by $`f`$ preserves these zeros and therefore preserves $`q`$ on $`D`$, so its radical is $`\langle f\rangle`$ and its quotient is anisotropic. Choose a basis $`d_1,d_2,f`$ of $`D`$ and $`z_*`$ outside $`D`$. Choose $`d_1=e`$ when $`e\in D\setminus\{f\}`$, or $`z_*=e`$ when $`e\notin D`$. By our choice of $`Q`$ in §3, $`z_*`$ is already orthogonal to $`A_0`$, the plane spanned by the vectors with labels 4 and 8 in $`U`$. Choose the basis $`(k_1,k_2)`$ of $`K`$ so that $`z_*`$ pairs to $`1,0`$ on it. Replace each $`d\in\{d_1,d_2,f\}`$ by $`d+\beta(z_*,d)k_1`$, and replace $`z_*`$ by $`z_*+q(z_*)k_1`$. These changes keep $`q`$ on $`D`$, make the lifted $`D`$ perpendicular to the new $`z_*`$, and give $`q(z_*)=0`$ in the new basis. The changes preserve orthogonality to $`A_0`$ and leave all outer evaluations unchanged. In the new labels the only mixed term is the product of the first bit on $`U`$ and the fourth bit on $`Q`$. The label of the outer direction is 1 for $`e\in D\setminus\{f\}`$, 4 for $`e=f`$, and 8 for $`e\notin D`$.

In type C, the five weight-$`36`$ words sum to zero and have no proper relation, since a relation or its complement would have at most two terms. Label four by 1, 2, 4, 8 and the fifth by 15. In this basis the polar matrix has zero diagonal and all off-diagonal entries 1, so it is invertible. Thus $`Q=U^\perp`$ inside $`C`$ is a complement. Since $`q|_U`$ has six zeros, $`N_Q`$ zeros on $`Q`$ give $`6N_Q+10(16-N_Q)=144`$, that is $`N_Q=4`$. These are exactly $`R_C`$ by §1. Put the anisotropic quotient on the first two bits and the radical on the last two. Choose the first quotient vector to be represented by $`e`$ if $`e\notin R_C`$, or the first radical vector to be $`e`$ if $`e\in R_C`$, giving label 1 or 4.

The published bridge checks these standardizations on finite labels. The tests range over the 16-bit masks for the $`U`$ support and outer columns, the two mixed linear forms in type B, and the ten coefficients of a quadratic form on $`Q`$. They establish that there is no admissible input without a verified basis change, and no rank-two B input with zero count 144. See [`Binary73.TypeBC.Bridge.chk1B`][lean-check1b], [`Binary73.TypeBC.Bridge.chk1C`][lean-check1c], [`Binary73.TypeBC.Bridge.chk2`][lean-checkouter], [`Binary73.TypeBC.Bridge.chk3C`][lean-check3c], [`Binary73.TypeBC.Bridge.chkB1`][lean-checkb1], [`Binary73.TypeBC.Bridge.chkB2`][lean-checkb2], [`Binary73.TypeBC.Bridge.typeB_std`][lean-stdB] and [`Binary73.TypeBC.Bridge.typeC_std`][lean-stdC]. These are bridge checks. The nonexistence of the resulting column sets uses separate certificates.

Every column in these coordinates is a pair $`(\lambda,p)\in U^\vee\times Q^\vee`$. For each $`\lambda\ne0`$ let $`P_\lambda`$ be the subset of second labels of that group. Projectivity makes the labels within the group distinct. Thus $`|P_\lambda|=m_\lambda`$. The model weight is

~~~math
 W(u,z)=b(z)+\sum_{\lambda\ne0}\#\{p\in P_\lambda:\lambda(u)+p(z)=1\}.
~~~

In a real code this is exactly $`w(u+z)`$, and for every nonzero $`(u,z)`$ it is at least 34, at most the model's upper bound $`\mathrm{ub}`$, and congruent to $`2q(u,z)`$ modulo 4. This is [`Binary73.TypeBC.Model.Valid`][lean-valid], supplied from the code by [`Binary73.TypeBC.Bridge.valid_of_std`][lean-validstd]. The upper bound 73 is automatic. The sharper bound 58 follows from [`Binary73.TypeBC.weight_cap_proj`][lean-cap]. Appendix B gives the moment calculation behind it.

| Type and marked direction | Model parameters $`(e,\mathrm{ub})`$ | Lean exclusion |
|---|---|---|
| B, $`s=0,\ q(e)=1`$ | $`(1,58)`$ | [`Binary73.TypeBC.Small.B0a.none`][lean-none0] |
| B, $`s=0,\ q(e)=0`$ | $`(4,58)`$ | [`Binary73.TypeBC.Small.B0b.none`][lean-none1] |
| B, $`s=1,\ e\in D`$ and $`e\ne f`$ | $`(1,73)`$ | [`Binary73.TypeBC.Data.B1.none`][lean-none2] |
| B, $`s=1,\ e=f`$ | $`(4,73)`$ | [`Binary73.TypeBC.Data.B2.none`][lean-none3] |
| B, $`s=1,\ e\notin D`$ | $`(8,58)`$ | [`Binary73.TypeBC.Small.B3.none`][lean-none4] |
| C, $`e\notin R_C`$ | $`(1,73)`$ | [`Binary73.TypeBC.Data.C1.none`][lean-none5] |
| C, $`e\in R_C`$ | $`(4,73)`$ | [`Binary73.TypeBC.Data.C2.none`][lean-none6] |

In the four larger cases the 29 candidate lists describe 15 column groups and the 14 ordinary directions, those with outer weight 4. A row retains the 15 integers $`t_\lambda(z)=\#\{p\in P_\lambda:p(z)=1\}`$. The sum of its 16 weights is $`520+16b(z)`$, so in the representation $`W=34+2(1-q)+4k_z`$ the sum of the increments is fixed. The nonconstant coefficient of the weight row at $`\lambda`$ is $`8(2t_\lambda(z)-m_\lambda)`$. Thus enumerating the nonnegative increments of the fixed sum covers all row counts, and values outside $`0\le t_\lambda(z)\le m_\lambda`$ are discarded. The column candidates cover subsets of the prescribed size and must agree with these counts. In B2 and C2, one row and one column can first be put in checked representative lists by transformations preserving the model. See [`Binary73.TypeBC.RowMem.row_mem`][lean-rowmem], [`Binary73.TypeBC.Assemble.row_eqs`][lean-roweqs] and [`Binary73.TypeBC.Sym.valid_act`][lean-sym].

Each replay operation retains every assignment satisfying the required agreements. An elementary terminal has an empty list after applying its filters, or refers to a later entry that contains the remaining domains. Splitting covers the original domain. The ordinary recursion, used to finish B1, B2 and C1, is proved sound by [`Binary73.TypeBC.Replay.run_sound`][lean-runsound] and [`Binary73.TypeBC.Replay.chain`][lean-chain]. **C2 also has a special terminal, entry 492.** In that state every inner group has $`t_\lambda(4)=0`$. Since the marked direction is 4, the nonzero word $`(0,4)`$ has weight exactly $`b(4)=8`$, contradicting 34. This step uses [`Binary73.TypeBC.Replay.chain2`][lean-chain2] and [`Binary73.TypeBC.Replay.term_sound`][lean-termsound].

For the three small cases, the first searches constrain the group counts in selected directions. The next stage uses the possible numbers of group points in classes of a projection of the 16 labels to bound the counts in one further direction. The terminal search returns **zero** count vectors meeting the weight constraints for that direction, respectively 14, 8 and 4. Any genuine column configuration would give a counted vector, so zero such vectors suffices. See [`Binary73.TypeBC.Pipe.row_sound`][lean-rowsound] and [`Binary73.TypeBC.VecProof.dfsW_sound`][lean-dfssound].

The seven exclusions apply by [`Binary73.TypeBC.Bridge.excludes_typeB`][lean-exB] and [`Binary73.TypeBC.Bridge.excludes_typeC`][lean-exC]. With type A this proves [`Binary73.ThreeCells.excludes_ABC_cells`][lean-allABC], which gives the theorem using the three-way split in §1.

The division of the problem into cases and the setting of these three cases follow S. Kurz's unpublished notes (personal communication), as acknowledged in the [README][readme].

## Appendix A. Type A terminal checks

A *frame* is a choice of seven generating words of the section over $`D`$, four in $`U`$ and three lifting the directions of $`D`$. Its labels allow restrictions of a physical word to be compared across rows and across groups of coordinates. A *key* records the normalized placement and the associated row information used in a finite check. The coverage lemmas show that a real arrangement has a key in the lists and that its actual rows are among the allowed rows for that key. A *radical plane* in these tests is one of the seven two-dimensional subspaces of a three-bit space of labels. The check that the actual two-dimensional radical of $`C`$ has one of those labels is [`Binary73.F4T1.one_shape`][lean-shape].

Some checks also fix *column counts*: these record how many coordinates in an inner group have each allowed pattern of evaluations on the chosen directions. In the frame tests, the chosen lift of $`e`$ is 1 on all eight outer coordinates.

The following table uses $`(n_F,n_E,n_T)`$. For a row-only argument, the input is the row inferred from the physical groups. For a frame argument, the table describes the objects covered and the final test. When the table gives a number of keys or entries, it counts the stored list at the indicated stage. Different branches prune their lists in different ways. The zero asserted for a case is zero admissible physical configurations after the terminal contradiction, even if the list of intermediate keys is nonempty. Some cases use algebra on a physical row and have no terminal enumeration to count.

| Counts | Lean conclusion | Input and terminal obstruction |
|---|---|---|
| (0,0,8) | [`Binary73.Trunk51.leaf008_impossible`][lean-leaf008] | Seven physical generating rows for the all-T arrangement. Extract a nonzero combination of weight below 34. |
| (0,1,7) | [`Binary73.E1T7.excludes_leaf017`][lean-leaf017] | One E group fixes the odd coefficients of the $`e`$-row. They force a difference sum larger than the available row mass. |
| (0,2,6) | [`Binary73.E2T6.excludes_leaf026`][lean-leaf026] | Two E groups fix the odd differences. Pair sums cannot meet their total, frequency bounds and the individual weight cap. |
| (0,3,5) | [`Binary73.E3T5.excludes_leaf035`][lean-leaf035] | Three E groups fix the odd coefficients. The inverse transform violates the difference budget under the weight cap. |
| (0,4,4) | [`Binary73.E4T4.excludes_leaf044`][lean-leaf044] | Four E groups fix the odd differences. No compatible pair sums meet the total and nonconstant frequency bounds. |
| (0,5,3) | [`Binary73.E5T3.excludes_leaf053`][lean-leaf053] | 128 stored keys for normalized groups and rows. A weight-58 word in the $`e`$-row yields a contradiction directly or after fixing the possible column counts. |
| (0,6,2) | [`Binary73.E6T2.excludes_leaf062`][lean-leaf062] | 359 stored keys for normalized groups and rows. An empty row list, or a checked obstruction before or after fixing the possible column counts, excludes each key. |
| (0,7,1) | [`Binary73.E7T1.excludes_leaf071`][lean-leaf071] | 240 stored keys for normalized groups and rows. A one-word test gives a contradiction for each key. |
| (0,8,0) | [`Binary73.E8T0.excludes_leaf080`][lean-leaf080] | The $`e`$-row difference has a spike or four entries of magnitude 3. The spike is excluded separately. All 1,328 listed keys in the second case have an empty row list or a checked obstruction for each radical plane. |
| (1,0,7) | [`Binary73.F1T7.excludes_leaf107`][lean-leaf107] | The odd and even frequencies of the $`e`$-row and their pair sums contradict the row bounds. |
| (1,1,6) | [`Binary73.F1E1.excludes_leaf116`][lean-leaf116] | The one F and one E group determine the $`e`$-row differences. The weight cap and the total difference budget are incompatible. |
| (1,2,5) | [`Binary73.F1E2.excludes_leaf125`][lean-leaf125] | The F/E/T pattern fixes the odd differences. No even pair sums meet the row cap, total and frequency constraints together. |
| (1,3,4) | [`Binary73.F1E3.excludes_leaf134`][lean-leaf134] | Eight stored keys for normalized frames and compatible row lists. The terminal tests exclude every key. |
| (1,4,3) | [`Binary73.F1E4.excludes_leaf143`][lean-leaf143] | 36 stored keys for normalized frames and compatible rows. For each key, a word of weight 56 in the $`e`$-coset fails the test for every radical plane. |
| (1,5,2) | [`Binary73.F1E5.excludes_leaf152`][lean-leaf152] | 260 stored keys for frames and compatible row lists. The test yields a contradiction directly or for every permitted choice of column counts. |
| (1,6,1) | [`Binary73.F1E6.excludes_leaf161`][lean-leaf161] | 348 stored keys for frames and simultaneous row constraints. Each key gives a checked contradiction for the actual radical plane. |
| (1,7,0) | [`Binary73.F1E7.excludes_leaf170`][lean-leaf170] | Eight stored keys for normalized frames with compatible column counts. Each key yields a checked contradiction. |
| (2,0,6) | [`Binary73.F2Hand99.excludes_leaf206`][lean-leaf206] | Algebra on the $`e`$-row with two exceptional frequencies. Its four-point support forces mass at least 16 on an affine plane, exceeding the upper bound 14 from the even coefficients. |
| (2,1,5) | [`Binary73.F2E1.excludes_leaf215`][lean-leaf215] | Pairs of $`f`$- and $`e`$-row data, each given by a mask of the odd Walsh signs and counts from the seven other groups. Every permitted pair conflicts in the shared column counts. |
| (2,2,4) | [`Binary73.F2E2.excludes_leaf224`][lean-leaf224] | Eight stored keys for normalized $`f/e`$ placements and compatible rows. Four have an empty row list. For the other four, the word $`f`$ fails the test for every radical plane. |
| (2,3,3) | [`Binary73.F2E3.excludes_leaf233`][lean-leaf233] | 92 stored keys for normalized $`f/e`$ placements and retained row lists. An empty list or a checked failed test for each radical plane excludes the key. |
| (2,4,2) | [`Binary73.F2E4.excludes_leaf242`][lean-leaf242] | Seven normalized placement shapes, with 944 stored keys across their compatible row lists. Where needed the test fixes the possible column counts and rules out each choice. |
| (2,5,1) | [`Binary73.F2E5.excludes_leaf251`][lean-leaf251] | 780 stored keys for normalized $`f/e`$ placements and row lists with the permissible column counts. Every choice of counts yields a contradiction. |
| (2,6,0) | [`Binary73.F2E6.excludes_leaf260`][lean-leaf260] | 410 stored keys for normalized placements with six E groups. The row bounds give a contradiction directly or after fixing the possible column counts. |
| (3,0,5) | [`Binary73.F3T5.excludes_leaf305`][lean-leaf305] | Normalized triple of F groups, simultaneous $`f`$- and $`e`$-rows and compatible column options. Each surviving $`e`$-row's pair sums have a checked rejection. |
| (3,1,4) | [`Binary73.F3T4.excludes_leaf314`][lean-leaf314] | Two stored entries for the normalized rows. Two selected words in the $`f`$-coset fail the joint bound for the actual radical plane. |
| (3,2,3) | [`Binary73.F3T3.excludes_leaf323`][lean-leaf323] | 30 stored entries for normalized rows. For each radical plane, a joint bound fails for at least one of the offset pairs $`(0,0)`$, $`(0,2)`$ or $`(0,3)`$ in the coset $`f+U`$. The repeated offset $`(0,0)`$ is the single-word case. |
| (3,3,2) | [`Binary73.F3T2.excludes_leaf332`][lean-leaf332] | 54 stored entries for normalized rows. For each entry and radical plane the check selects a single word, either $`f`$ or $`e+u`$ for some $`u\in U`$, that fails the bound. |
| (3,4,1) | [`Binary73.F3T1.excludes_leaf341`][lean-leaf341] | 36 stored entries for normalized rows. A selected offset supplies a checked contradiction for each radical plane. |
| (3,5,0) | [`Binary73.F3T0.excludes_leaf350`][lean-leaf350] | 26 stored entries for normalized rows with three F and five E groups. For each radical plane the test uses either one word in the $`f`$-coset or the fixed pair of words in that coset with offsets 0 and 4. |
| (4,0,4) | [`Binary73.F4Close88.excludes_leaf404`][lean-leaf404] | Normalized four-F placements and the simultaneous rows attached to them. Checks discard inadmissible initial rows and exclude every remaining choice of rows. |
| (4,1,3) | [`Binary73.F4Close88.excludes_leaf413`][lean-leaf413] | The same four-F covering as for (4,0,4), with one E group. The checked restrictions exclude every remaining choice of rows. |
| (4,2,2) | [`Binary73.F4T2.excludes_leaf422`][lean-leaf422] | Four-F frames with two E groups and their compatible rows. The checked restrictions exclude all frames with these rows. |
| (4,3,1) | [`Binary73.F4T1.excludes_leaf431`][lean-leaf431] | The three-E four-F frames, compatible rows and possible radical planes. No frame passes the final word tests. |
| (4,4,0) | [`Binary73.F4T0.excludes_leaf440`][lean-leaf440] | The four-E four-F frames and candidate row lists. The checked restrictions exclude each remaining frame. |
| (6,0,2) | [`Binary73.F6Excl58.excludes_leaf602`][lean-leaf602] | The six F groups force a common large entry in the $`f`$-row. At that entry the normalized contribution is at least 2 locally and at most 1 globally. |
| (6,1,1) | [`Binary73.F6Excl58.excludes_leaf611`][lean-leaf611] | The same six-F bound with one E and one T group. At the same physical large entry the bounds are 2 locally and 1 globally. |
| (6,2,0) | [`Binary73.Leaf62056.excludes_leaf620`][lean-leaf620] | The six F groups force a large entry. The normalized local mass is at least 10, while the global bound is 9. |
| (8,0,0) | [`Binary73.Leaf80054.excludes_leaf800`][lean-leaf800] | Eight F groups force a large entry and zero coordinates of the chosen word. The specified six cosets already contribute at least 72, but the global bound is 60. |

For the eight-E case, the paired differences in the $`e`$-row have either one nonzero entry of magnitude 6 (the spike) or four of magnitude 3. The spike yields a large weight and is excluded separately. In the second case, the saved list has 1,328 entries in 49 blocks. In 48 entries some row list is empty. In the other 1,280, every required row list is a singleton, the rows pass the profile check, and each of the seven radical planes has a certified contradiction using one word or a joint test on two words. Every listed entry is excluded by one of these two checks. See [`Binary73.E8T0.e_spectrum`][lean-eSpectrum], [`Binary73.E8T0.spike_impossible`][lean-eSpike], [`Binary73.E8T0.shelves`][lean-eShelf], [`Binary73.E8T0.all_roots`][lean-eRoots] and [`Binary73.E8T0.reject_frame`][lean-eReject].

The five four-F leaves share a list of 38 normalized four-F placement representatives. Their tests differ with the E/T counts.

The appendix gives the finite inputs and their rejection conditions. It does not reproduce the normalization, pruning or row-transport proofs of every branch. For example, the proof that the 732 records cover the actual rows, the section bound 1024 in the case $`e=f`$, the all-T transport, and the coverage of the frames and their terminal tests in the table are supplied by Lean. In type B/C the finite standardizations, table-coverage guards, and complete certificate replays are likewise supplied by Lean. In the heavy-word argument the normalizations of the slices and the complete mask checks are also code-checked. The correspondence of these steps with their mathematical statements does not constitute a hand verification of each entry.

## Appendix B. The moment bound and the column-model checks

Let $`I(x)`$ be the indicator of $`q(x)=0`$, $`n_R`$ the number of coordinates annihilating $`R_C`$, and $`a(0)=0`$, $`a(x)=w(x)-34`$ otherwise. The column characters of the projective code have zero sum and are pairwise orthogonal. Apply this to the expansion of the product of $`w(x)-34`$ and $`w(x+c)-34`$, then correct the two terms $`x=0,c`$ to use $`a`$ instead. For $`c\ne0`$ this gives

~~~math
 \sum_x a(x)a(x+c)=3960-60w(c).
~~~

For example, writing $`L(x)=73-2w(x)`$ gives $`\sum_xL(x)L(x+c)=256L(c)`$ and $`2(w(x)-34)=5-L(x)`$, which gives the identity after the two corrections. This is [`Binary73.TypeBC.global_pairs_proj`][lean-moment].

Put $`M(c)=\sum_x (w(x)-34)I(x+c)`$ and $`J(c)=\sum_x I(x)I(x+c)`$. For a nonzero coordinate character $`\ell`$, $`\sum_x I(x)(-1)^{\ell(x)}`$ vanishes unless $`\ell`$ annihilates $`R_C`$, and has absolute value at most 16 otherwise, by the quadratic character-sum argument. Thus $`2M(c)\ge5\cdot144-16n_R`$. The sum $`J(c)`$ is 144 for $`c\in R_C`$ and 80 otherwise: $`q(x+c)+q(x)`$ is constant zero in the first case and a nonconstant affine linear function in the second. Expanding the nonnegative product sum for $`a(x)-2(I(x)-1_{x=0})`$, with its translate by $`c`$, gives

~~~math
 0\le3960-56w(c)-136-4M(c)+4J(c)-144I(c).
~~~

Substitution yields $`14w(c)\le 8n_R+704`$, $`8n_R+640`$ or $`8n_R+676`$, according as $`c`$ is radical, nonradical with $`q(c)=0`$, or has $`q(c)=1`$. The three nonzero radical words have total weight $`146-2n_R`$, each at least 36. Hence $`n_R\le19`$, and $`2n_R\le74-w(c)`$ for a nonzero radical word $`c`$. Applying the residues gives bounds 52, 56 and 58 in the three cases. See [`Binary73.TypeBC.weight_bound_proj`][lean-bound] and [`Binary73.TypeBC.weight_cap_proj`][lean-cap].

For the large models, the following are the stored counts for the 14 ordinary rows and the checked certificate pieces. The middle column counts entries in candidate row lists; the last column counts replay pieces and notes the extra terminal. In B2 the first ordinary row has 240 full possibilities and 52 selected representatives; in C2 it has 969 full possibilities and 39 selected representatives. The totals below count the entries as stored, after those two reductions where applicable.

| Case | Entries summed over the 14 row lists | Proof pieces and extra terminals |
|---|---:|---|
| B1 | 58,096 | 27 replay pieces |
| B2 | 28,324 | 185 replay pieces |
| C1 | 42,636 | 548 replay pieces |
| C2 | 32,016 | 492 replay pieces and the weight-8 terminal |

The coverage check maps any genuine code into these candidate sets, including the representatives where required. The replay checks imply zero compatible assignments from the initial state in all four cases. This is a different assertion from returning zero rows in every intermediate table. In the three small models, the final directional checks are [`Binary73.TypeBC.Small.B0a.last`][lean-last0], [`Binary73.TypeBC.Small.B0b.last`][lean-last1] and [`Binary73.TypeBC.Small.B3.last`][lean-last2], which return zero admissible vectors on the refined domains. Those final checks need only cover the image of any valid column configuration.

[rev]: https://github.com/yygotm/binary-linear-73-8-34-three-cells/tree/e9c58710cec747b1fd6d77618896387774a6dbaa
[readme]: README.md
[lean-top]: https://github.com/yygotm/binary-linear-73-8-34-three-cells/blob/e9c58710cec747b1fd6d77618896387774a6dbaa/Binary73/ThreeCells.lean#L241
[lean-types]: https://github.com/yygotm/binary-linear-73-8-34-three-cells/blob/e9c58710cec747b1fd6d77618896387774a6dbaa/Binary73/ThreeCells.lean#L122
[lean-qrad]: https://github.com/yygotm/binary-linear-73-8-34-three-cells/blob/e9c58710cec747b1fd6d77618896387774a6dbaa/Binary73/TypeBC/Core.lean#L165
[lean-cardrad]: https://github.com/yygotm/binary-linear-73-8-34-three-cells/blob/e9c58710cec747b1fd6d77618896387774a6dbaa/Binary73/TypeBC/Core.lean#L192
[lean-outerge]: https://github.com/yygotm/binary-linear-73-8-34-three-cells/blob/e9c58710cec747b1fd6d77618896387774a6dbaa/Binary73/TypeBC/BridgeOuter.lean#L178
[lean-full]: https://github.com/yygotm/binary-linear-73-8-34-three-cells/blob/e9c58710cec747b1fd6d77618896387774a6dbaa/Binary73/ThreeCells.lean#L12
[lean-word38]: https://github.com/yygotm/binary-linear-73-8-34-three-cells/blob/e9c58710cec747b1fd6d77618896387774a6dbaa/Binary73/Heavy71C/Word38.lean#L199
[lean-norm38]: https://github.com/yygotm/binary-linear-73-8-34-three-cells/blob/e9c58710cec747b1fd6d77618896387774a6dbaa/Binary73/Heavy71C/Word38.lean#L82
[lean-shift38]: https://github.com/yygotm/binary-linear-73-8-34-three-cells/blob/e9c58710cec747b1fd6d77618896387774a6dbaa/Binary73/Heavy71C/Comp38b.lean#L341
[lean-tri38]: https://github.com/yygotm/binary-linear-73-8-34-three-cells/blob/e9c58710cec747b1fd6d77618896387774a6dbaa/Binary73/Heavy71C/Comp38b.lean#L414
[lean-back38]: https://github.com/yygotm/binary-linear-73-8-34-three-cells/blob/e9c58710cec747b1fd6d77618896387774a6dbaa/Binary73/Heavy71C/Blocks.lean#L178
[lean-coreA]: https://github.com/yygotm/binary-linear-73-8-34-three-cells/blob/e9c58710cec747b1fd6d77618896387774a6dbaa/Binary73/Heavy71C/TypeA.lean#L262
[lean-halfA]: https://github.com/yygotm/binary-linear-73-8-34-three-cells/blob/e9c58710cec747b1fd6d77618896387774a6dbaa/Binary73/Heavy71C/CompA.lean#L114
[lean-pairA]: https://github.com/yygotm/binary-linear-73-8-34-three-cells/blob/e9c58710cec747b1fd6d77618896387774a6dbaa/Binary73/Heavy71C/CompA.lean#L45
[lean-red]: https://github.com/yygotm/binary-linear-73-8-34-three-cells/blob/e9c58710cec747b1fd6d77618896387774a6dbaa/Binary73/Heavy71C/Reduce.lean#L152
[lean-normB]: https://github.com/yygotm/binary-linear-73-8-34-three-cells/blob/e9c58710cec747b1fd6d77618896387774a6dbaa/Binary73/Heavy71C/TypeB.lean#L58
[lean-typeBheavy]: https://github.com/yygotm/binary-linear-73-8-34-three-cells/blob/e9c58710cec747b1fd6d77618896387774a6dbaa/Binary73/Heavy71C/TypeB.lean#L414
[lean-joinB]: https://github.com/yygotm/binary-linear-73-8-34-three-cells/blob/e9c58710cec747b1fd6d77618896387774a6dbaa/Binary73/Heavy71C/TypeB.lean#L201
[lean-finB]: https://github.com/yygotm/binary-linear-73-8-34-three-cells/blob/e9c58710cec747b1fd6d77618896387774a6dbaa/Binary73/Heavy71C/TypeB.lean#L209
[lean-heavy]: https://github.com/yygotm/binary-linear-73-8-34-three-cells/blob/e9c58710cec747b1fd6d77618896387774a6dbaa/Binary73/Heavy71C/Main.lean#L16
[lean-short]: https://github.com/yygotm/binary-linear-73-8-34-three-cells/blob/e9c58710cec747b1fd6d77618896387774a6dbaa/Binary73/Shortening.lean#L68
[lean-parent]: https://github.com/yygotm/binary-linear-73-8-34-three-cells/blob/e9c58710cec747b1fd6d77618896387774a6dbaa/Binary73/Parent.lean#L9
[lean-proj]: https://github.com/yygotm/binary-linear-73-8-34-three-cells/blob/e9c58710cec747b1fd6d77618896387774a6dbaa/Binary73/ThreeCells.lean#L63
[lean-outereps]: https://github.com/yygotm/binary-linear-73-8-34-three-cells/blob/e9c58710cec747b1fd6d77618896387774a6dbaa/Binary73/TypeBC/BridgeC2.lean#L237
[lean-outerset]: https://github.com/yygotm/binary-linear-73-8-34-three-cells/blob/e9c58710cec747b1fd6d77618896387774a6dbaa/Binary73/TypeBC/BridgeGen.lean#L266
[lean-rows]: https://github.com/yygotm/binary-linear-73-8-34-three-cells/blob/e9c58710cec747b1fd6d77618896387774a6dbaa/Binary73/Rows51.lean#L82
[lean-score]: https://github.com/yygotm/binary-linear-73-8-34-three-cells/blob/e9c58710cec747b1fd6d77618896387774a6dbaa/Binary73/Rows51.lean#L111
[lean-heavyrow]: https://github.com/yygotm/binary-linear-73-8-34-three-cells/blob/e9c58710cec747b1fd6d77618896387774a6dbaa/Binary73/HeavyRow51.lean#L38
[lean-framepair]: https://github.com/yygotm/binary-linear-73-8-34-three-cells/blob/e9c58710cec747b1fd6d77618896387774a6dbaa/Binary73/Frame51.lean#L104
[lean-snotzero]: https://github.com/yygotm/binary-linear-73-8-34-three-cells/blob/e9c58710cec747b1fd6d77618896387774a6dbaa/Binary73/Zero51.lean#L59
[lean-locpair]: https://github.com/yygotm/binary-linear-73-8-34-three-cells/blob/e9c58710cec747b1fd6d77618896387774a6dbaa/Binary73/LocalPairs51.lean#L46
[lean-outside]: https://github.com/yygotm/binary-linear-73-8-34-three-cells/blob/e9c58710cec747b1fd6d77618896387774a6dbaa/Binary73/Outside51.lean#L12
[lean-profile]: https://github.com/yygotm/binary-linear-73-8-34-three-cells/blob/e9c58710cec747b1fd6d77618896387774a6dbaa/Binary73/Profile52.lean#L50
[lean-fits]: https://github.com/yygotm/binary-linear-73-8-34-three-cells/blob/e9c58710cec747b1fd6d77618896387774a6dbaa/Binary73/Flip53.lean#L55
[lean-noprofile]: https://github.com/yygotm/binary-linear-73-8-34-three-cells/blob/e9c58710cec747b1fd6d77618896387774a6dbaa/Binary73/Finish53.lean#L75
[lean-record]: https://github.com/yygotm/binary-linear-73-8-34-three-cells/blob/e9c58710cec747b1fd6d77618896387774a6dbaa/Binary73/Finish53.lean#L113
[lean-partition]: https://github.com/yygotm/binary-linear-73-8-34-three-cells/blob/e9c58710cec747b1fd6d77618896387774a6dbaa/Binary73/Partition51.lean#L43
[lean-cut]: https://github.com/yygotm/binary-linear-73-8-34-three-cells/blob/e9c58710cec747b1fd6d77618896387774a6dbaa/Binary73/Coverage51.lean#L85
[lean-incidence]: https://github.com/yygotm/binary-linear-73-8-34-three-cells/blob/e9c58710cec747b1fd6d77618896387774a6dbaa/Binary73/Incidence51.lean#L74
[lean-closeA]: https://github.com/yygotm/binary-linear-73-8-34-three-cells/blob/e9c58710cec747b1fd6d77618896387774a6dbaa/Binary73/TypeACell.lean#L63
[lean-first]: https://github.com/yygotm/binary-linear-73-8-34-three-cells/blob/e9c58710cec747b1fd6d77618896387774a6dbaa/Binary73/Heavy71C/FirstCell.lean#L12
[lean-check1b]: https://github.com/yygotm/binary-linear-73-8-34-three-cells/blob/e9c58710cec747b1fd6d77618896387774a6dbaa/Binary73/TypeBC/BridgeFin.lean#L52
[lean-check1c]: https://github.com/yygotm/binary-linear-73-8-34-three-cells/blob/e9c58710cec747b1fd6d77618896387774a6dbaa/Binary73/TypeBC/BridgeFin.lean#L40
[lean-checkouter]: https://github.com/yygotm/binary-linear-73-8-34-three-cells/blob/e9c58710cec747b1fd6d77618896387774a6dbaa/Binary73/TypeBC/BridgeFin.lean#L62
[lean-check3c]: https://github.com/yygotm/binary-linear-73-8-34-three-cells/blob/e9c58710cec747b1fd6d77618896387774a6dbaa/Binary73/TypeBC/BridgeFin.lean#L618
[lean-checkb1]: https://github.com/yygotm/binary-linear-73-8-34-three-cells/blob/e9c58710cec747b1fd6d77618896387774a6dbaa/Binary73/TypeBC/BridgeFinB.lean#L49
[lean-checkb2]: https://github.com/yygotm/binary-linear-73-8-34-three-cells/blob/e9c58710cec747b1fd6d77618896387774a6dbaa/Binary73/TypeBC/BridgeFinB.lean#L82
[lean-stdB]: https://github.com/yygotm/binary-linear-73-8-34-three-cells/blob/e9c58710cec747b1fd6d77618896387774a6dbaa/Binary73/TypeBC/BridgeB3.lean#L86
[lean-stdC]: https://github.com/yygotm/binary-linear-73-8-34-three-cells/blob/e9c58710cec747b1fd6d77618896387774a6dbaa/Binary73/TypeBC/BridgeC2.lean#L307
[lean-valid]: https://github.com/yygotm/binary-linear-73-8-34-three-cells/blob/e9c58710cec747b1fd6d77618896387774a6dbaa/Binary73/TypeBC/Model.lean#L48
[lean-validstd]: https://github.com/yygotm/binary-linear-73-8-34-three-cells/blob/e9c58710cec747b1fd6d77618896387774a6dbaa/Binary73/TypeBC/BridgeGen.lean#L358
[lean-cap]: https://github.com/yygotm/binary-linear-73-8-34-three-cells/blob/e9c58710cec747b1fd6d77618896387774a6dbaa/Binary73/TypeBC/CoreProj.lean#L124
[lean-none0]: https://github.com/yygotm/binary-linear-73-8-34-three-cells/blob/e9c58710cec747b1fd6d77618896387774a6dbaa/Binary73/TypeBC/Small/B0a/Final.lean#L42
[lean-none1]: https://github.com/yygotm/binary-linear-73-8-34-three-cells/blob/e9c58710cec747b1fd6d77618896387774a6dbaa/Binary73/TypeBC/Small/B0b/Final.lean#L42
[lean-none2]: https://github.com/yygotm/binary-linear-73-8-34-three-cells/blob/e9c58710cec747b1fd6d77618896387774a6dbaa/Binary73/TypeBC/Data/B1/Final.lean#L963
[lean-none3]: https://github.com/yygotm/binary-linear-73-8-34-three-cells/blob/e9c58710cec747b1fd6d77618896387774a6dbaa/Binary73/TypeBC/Data/B2/Final.lean#L1377
[lean-none4]: https://github.com/yygotm/binary-linear-73-8-34-three-cells/blob/e9c58710cec747b1fd6d77618896387774a6dbaa/Binary73/TypeBC/Small/B3/Final.lean#L42
[lean-none5]: https://github.com/yygotm/binary-linear-73-8-34-three-cells/blob/e9c58710cec747b1fd6d77618896387774a6dbaa/Binary73/TypeBC/Data/C1/Final.lean#L2003
[lean-none6]: https://github.com/yygotm/binary-linear-73-8-34-three-cells/blob/e9c58710cec747b1fd6d77618896387774a6dbaa/Binary73/TypeBC/Data/C2/Final.lean#L2173
[lean-rowmem]: https://github.com/yygotm/binary-linear-73-8-34-three-cells/blob/e9c58710cec747b1fd6d77618896387774a6dbaa/Binary73/TypeBC/RowMem.lean#L159
[lean-roweqs]: https://github.com/yygotm/binary-linear-73-8-34-three-cells/blob/e9c58710cec747b1fd6d77618896387774a6dbaa/Binary73/TypeBC/Assemble.lean#L13
[lean-sym]: https://github.com/yygotm/binary-linear-73-8-34-three-cells/blob/e9c58710cec747b1fd6d77618896387774a6dbaa/Binary73/TypeBC/Sym.lean#L209
[lean-runsound]: https://github.com/yygotm/binary-linear-73-8-34-three-cells/blob/e9c58710cec747b1fd6d77618896387774a6dbaa/Binary73/TypeBC/ReplayProof.lean#L345
[lean-chain]: https://github.com/yygotm/binary-linear-73-8-34-three-cells/blob/e9c58710cec747b1fd6d77618896387774a6dbaa/Binary73/TypeBC/ReplayProof.lean#L373
[lean-chain2]: https://github.com/yygotm/binary-linear-73-8-34-three-cells/blob/e9c58710cec747b1fd6d77618896387774a6dbaa/Binary73/TypeBC/Chain2.lean#L14
[lean-termsound]: https://github.com/yygotm/binary-linear-73-8-34-three-cells/blob/e9c58710cec747b1fd6d77618896387774a6dbaa/Binary73/TypeBC/Chain2.lean#L40
[lean-rowsound]: https://github.com/yygotm/binary-linear-73-8-34-three-cells/blob/e9c58710cec747b1fd6d77618896387774a6dbaa/Binary73/TypeBC/Pipe.lean#L244
[lean-dfssound]: https://github.com/yygotm/binary-linear-73-8-34-three-cells/blob/e9c58710cec747b1fd6d77618896387774a6dbaa/Binary73/TypeBC/VecProof.lean#L358
[lean-exB]: https://github.com/yygotm/binary-linear-73-8-34-three-cells/blob/e9c58710cec747b1fd6d77618896387774a6dbaa/Binary73/TypeBC/BridgeMain.lean#L24
[lean-exC]: https://github.com/yygotm/binary-linear-73-8-34-three-cells/blob/e9c58710cec747b1fd6d77618896387774a6dbaa/Binary73/TypeBC/BridgeCMain.lean#L22
[lean-allABC]: https://github.com/yygotm/binary-linear-73-8-34-three-cells/blob/e9c58710cec747b1fd6d77618896387774a6dbaa/Binary73/ThreeCells.lean#L70
[lean-shape]: https://github.com/yygotm/binary-linear-73-8-34-three-cells/blob/e9c58710cec747b1fd6d77618896387774a6dbaa/Binary73/F4Rad89.lean#L31
[lean-leaf008]: https://github.com/yygotm/binary-linear-73-8-34-three-cells/blob/e9c58710cec747b1fd6d77618896387774a6dbaa/Binary73/Coincident51.lean#L108
[lean-leaf017]: https://github.com/yygotm/binary-linear-73-8-34-three-cells/blob/e9c58710cec747b1fd6d77618896387774a6dbaa/Binary73/E1Row108.lean#L88
[lean-leaf026]: https://github.com/yygotm/binary-linear-73-8-34-three-cells/blob/e9c58710cec747b1fd6d77618896387774a6dbaa/Binary73/E2Row109.lean#L105
[lean-leaf035]: https://github.com/yygotm/binary-linear-73-8-34-three-cells/blob/e9c58710cec747b1fd6d77618896387774a6dbaa/Binary73/E3Row110.lean#L105
[lean-leaf044]: https://github.com/yygotm/binary-linear-73-8-34-three-cells/blob/e9c58710cec747b1fd6d77618896387774a6dbaa/Binary73/E4Row112.lean#L112
[lean-leaf053]: https://github.com/yygotm/binary-linear-73-8-34-three-cells/blob/e9c58710cec747b1fd6d77618896387774a6dbaa/Binary73/E5Close118.lean#L102
[lean-leaf062]: https://github.com/yygotm/binary-linear-73-8-34-three-cells/blob/e9c58710cec747b1fd6d77618896387774a6dbaa/Binary73/E6Close119.lean#L142
[lean-leaf071]: https://github.com/yygotm/binary-linear-73-8-34-three-cells/blob/e9c58710cec747b1fd6d77618896387774a6dbaa/Binary73/E7Close120.lean#L92
[lean-leaf080]: https://github.com/yygotm/binary-linear-73-8-34-three-cells/blob/e9c58710cec747b1fd6d77618896387774a6dbaa/Binary73/E8Close121.lean#L188
[lean-leaf107]: https://github.com/yygotm/binary-linear-73-8-34-three-cells/blob/e9c58710cec747b1fd6d77618896387774a6dbaa/Binary73/F1Row106.lean#L141
[lean-leaf116]: https://github.com/yygotm/binary-linear-73-8-34-three-cells/blob/e9c58710cec747b1fd6d77618896387774a6dbaa/Binary73/F1Row107.lean#L124
[lean-leaf125]: https://github.com/yygotm/binary-linear-73-8-34-three-cells/blob/e9c58710cec747b1fd6d77618896387774a6dbaa/Binary73/F1E2Row111.lean#L99
[lean-leaf134]: https://github.com/yygotm/binary-linear-73-8-34-three-cells/blob/e9c58710cec747b1fd6d77618896387774a6dbaa/Binary73/F1Close114.lean#L158
[lean-leaf143]: https://github.com/yygotm/binary-linear-73-8-34-three-cells/blob/e9c58710cec747b1fd6d77618896387774a6dbaa/Binary73/F1Close115.lean#L189
[lean-leaf152]: https://github.com/yygotm/binary-linear-73-8-34-three-cells/blob/e9c58710cec747b1fd6d77618896387774a6dbaa/Binary73/F1Close116.lean#L183
[lean-leaf161]: https://github.com/yygotm/binary-linear-73-8-34-three-cells/blob/e9c58710cec747b1fd6d77618896387774a6dbaa/Binary73/F1Close117.lean#L193
[lean-leaf170]: https://github.com/yygotm/binary-linear-73-8-34-three-cells/blob/e9c58710cec747b1fd6d77618896387774a6dbaa/Binary73/F1Close113.lean#L102
[lean-leaf206]: https://github.com/yygotm/binary-linear-73-8-34-three-cells/blob/e9c58710cec747b1fd6d77618896387774a6dbaa/Binary73/F2Hand99.lean#L160
[lean-leaf215]: https://github.com/yygotm/binary-linear-73-8-34-three-cells/blob/e9c58710cec747b1fd6d77618896387774a6dbaa/Binary73/F2Close100.lean#L26
[lean-leaf224]: https://github.com/yygotm/binary-linear-73-8-34-three-cells/blob/e9c58710cec747b1fd6d77618896387774a6dbaa/Binary73/F2Close101.lean#L34
[lean-leaf233]: https://github.com/yygotm/binary-linear-73-8-34-three-cells/blob/e9c58710cec747b1fd6d77618896387774a6dbaa/Binary73/F2Close102.lean#L59
[lean-leaf242]: https://github.com/yygotm/binary-linear-73-8-34-three-cells/blob/e9c58710cec747b1fd6d77618896387774a6dbaa/Binary73/F2Close105.lean#L27
[lean-leaf251]: https://github.com/yygotm/binary-linear-73-8-34-three-cells/blob/e9c58710cec747b1fd6d77618896387774a6dbaa/Binary73/F2Close104.lean#L236
[lean-leaf260]: https://github.com/yygotm/binary-linear-73-8-34-three-cells/blob/e9c58710cec747b1fd6d77618896387774a6dbaa/Binary73/F2Close103.lean#L147
[lean-leaf305]: https://github.com/yygotm/binary-linear-73-8-34-three-cells/blob/e9c58710cec747b1fd6d77618896387774a6dbaa/Binary73/F3Close93.lean#L41
[lean-leaf314]: https://github.com/yygotm/binary-linear-73-8-34-three-cells/blob/e9c58710cec747b1fd6d77618896387774a6dbaa/Binary73/F3Close94.lean#L10
[lean-leaf323]: https://github.com/yygotm/binary-linear-73-8-34-three-cells/blob/e9c58710cec747b1fd6d77618896387774a6dbaa/Binary73/F3Close95.lean#L49
[lean-leaf332]: https://github.com/yygotm/binary-linear-73-8-34-three-cells/blob/e9c58710cec747b1fd6d77618896387774a6dbaa/Binary73/F3Close96.lean#L79
[lean-leaf341]: https://github.com/yygotm/binary-linear-73-8-34-three-cells/blob/e9c58710cec747b1fd6d77618896387774a6dbaa/Binary73/F3Close97.lean#L58
[lean-leaf350]: https://github.com/yygotm/binary-linear-73-8-34-three-cells/blob/e9c58710cec747b1fd6d77618896387774a6dbaa/Binary73/F3Close98.lean#L47
[lean-leaf404]: https://github.com/yygotm/binary-linear-73-8-34-three-cells/blob/e9c58710cec747b1fd6d77618896387774a6dbaa/Binary73/F4Close88.lean#L115
[lean-leaf413]: https://github.com/yygotm/binary-linear-73-8-34-three-cells/blob/e9c58710cec747b1fd6d77618896387774a6dbaa/Binary73/F4Close88.lean#L111
[lean-leaf422]: https://github.com/yygotm/binary-linear-73-8-34-three-cells/blob/e9c58710cec747b1fd6d77618896387774a6dbaa/Binary73/F4Close91.lean#L67
[lean-leaf431]: https://github.com/yygotm/binary-linear-73-8-34-three-cells/blob/e9c58710cec747b1fd6d77618896387774a6dbaa/Binary73/F4Close89.lean#L67
[lean-leaf440]: https://github.com/yygotm/binary-linear-73-8-34-three-cells/blob/e9c58710cec747b1fd6d77618896387774a6dbaa/Binary73/F4Close92.lean#L67
[lean-leaf602]: https://github.com/yygotm/binary-linear-73-8-34-three-cells/blob/e9c58710cec747b1fd6d77618896387774a6dbaa/Binary73/F6Excl58.lean#L134
[lean-leaf611]: https://github.com/yygotm/binary-linear-73-8-34-three-cells/blob/e9c58710cec747b1fd6d77618896387774a6dbaa/Binary73/F6Excl58.lean#L128
[lean-leaf620]: https://github.com/yygotm/binary-linear-73-8-34-three-cells/blob/e9c58710cec747b1fd6d77618896387774a6dbaa/Binary73/Leaf62056.lean#L31
[lean-leaf800]: https://github.com/yygotm/binary-linear-73-8-34-three-cells/blob/e9c58710cec747b1fd6d77618896387774a6dbaa/Binary73/Leaf80054.lean#L80
[lean-eSpectrum]: https://github.com/yygotm/binary-linear-73-8-34-three-cells/blob/e9c58710cec747b1fd6d77618896387774a6dbaa/Binary73/E8Row121.lean#L55
[lean-eSpike]: https://github.com/yygotm/binary-linear-73-8-34-three-cells/blob/e9c58710cec747b1fd6d77618896387774a6dbaa/Binary73/E8Spike121.lean#L72
[lean-eShelf]: https://github.com/yygotm/binary-linear-73-8-34-three-cells/blob/e9c58710cec747b1fd6d77618896387774a6dbaa/Binary73/E8Shelf121.lean#L13
[lean-eRoots]: https://github.com/yygotm/binary-linear-73-8-34-three-cells/blob/e9c58710cec747b1fd6d77618896387774a6dbaa/Binary73/E8Close121.lean#L98
[lean-eReject]: https://github.com/yygotm/binary-linear-73-8-34-three-cells/blob/e9c58710cec747b1fd6d77618896387774a6dbaa/Binary73/E8Test121.lean#L83
[lean-moment]: https://github.com/yygotm/binary-linear-73-8-34-three-cells/blob/e9c58710cec747b1fd6d77618896387774a6dbaa/Binary73/TypeBC/CoreProj.lean#L23
[lean-bound]: https://github.com/yygotm/binary-linear-73-8-34-three-cells/blob/e9c58710cec747b1fd6d77618896387774a6dbaa/Binary73/TypeBC/CoreProj.lean#L87
[lean-last0]: https://github.com/yygotm/binary-linear-73-8-34-three-cells/blob/e9c58710cec747b1fd6d77618896387774a6dbaa/Binary73/TypeBC/Small/B0a/Final.lean#L40
[lean-last1]: https://github.com/yygotm/binary-linear-73-8-34-three-cells/blob/e9c58710cec747b1fd6d77618896387774a6dbaa/Binary73/TypeBC/Small/B0b/Final.lean#L40
[lean-last2]: https://github.com/yygotm/binary-linear-73-8-34-three-cells/blob/e9c58710cec747b1fd6d77618896387774a6dbaa/Binary73/TypeBC/Small/B3/Final.lean#L40

