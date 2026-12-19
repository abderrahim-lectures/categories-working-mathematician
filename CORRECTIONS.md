# Corrections to Mac Lane's original text

Errors found in *Categories for the Working Mathematician* (2nd ed., Springer 1998) and corrected in this rewrite. Each is repeated as a remark at its place in the chapter.

## Chapter I: Categories, Functors, and Natural Transformations
- chapters/01-categories-functors-natural-transformations/05-size-and-hom-sets.tex (Mac Lane I.6, Exercise 2(a); printed p. 24, PDF p. 38) | Original assumes only that f: I→B has domain I∈U, omitting that every value f_i is an element of U. Without that hypothesis the claim ⋃_i f_i∈U is false: take I={∅}∈U and f(∅)=U, so ⋃_i f_i=U∉U by the axiom of regularity. | Added 'and with every value f_i an element of U' and inserted Remark [Correction to the original] with the counterexample and the role of the hypothesis in part (b).

## Chapter 2 (II), Constructions on Categories
- Printed p. 38 (PDF p. 52): original text calls hom(-,c) and hom(b,-) the 'co- and contravariant hom-functors' in that order; by the definitions of II.2, hom(-,c) is contravariant and hom(b,-) is covariant. Corrected in the rewrite and recorded in remark rem:hom-variance-order.
- Printed p. 50 (PDF p. 64): in the converse sentence of the proof of Theorem 1 (free category), original text says the formula defines a functor D' : B → C; the functor goes D' : C_G → B. Corrected in the rewrite and recorded in remark rem:free-category-typo.

## III. Universals and Limits
- Mac Lane, Exercise III.1.4(a) (printed p. 59, PDF p. 73): the original states (G/M)/(N/M) ≅ G/M; the codomain must be G/N. Corrected to G/N in Exercise 3.1.4 and a 'Correction to the original' remark was added after the exercise.
- Mac Lane, Section III.4 kernel pair definition (printed p. 71, PDF p. 85): the original says any pair h, k: c → a with fh = fk factors through the kernel pair, although f: b → a; h and k must have codomain b. Corrected to c → b in Definition 3.4.7 and a 'Correction to the original' remark was added after its Lean listing.

## Chapter IV: Adjoints
- IV.7 Exercise 1 (PDF p. 102): writes C(X·a,c) ≅ Set(X,C(c,a)); correct is Set(X,C(a,c)), since maps X·a -> c are X-indexed families of maps a -> c. Corrected in the rewrite and a correction remark added.
- IV.9 Example 'the category of functions' (PDF p. 106): says for x notin S 'g x in T' and 'g x notin T'; g:S->T is defined only on S, so these should read f x. Corrected and recorded in a remark.
- IV.9 Example (PDF p. 106): the text writes j:{0,1,2}->{0,1} with j2=2, which is impossible; the original diagram has codomain {0,2} with j2=2. The rewrite uses codomain {0,1} and j2=1, with a remark recording this.
- IV.10 presheaf paragraph (PDF p. 107): describes functoriality 'for continuous maps U -> V'; in the category of open sets the arrows are inclusions, so the functoriality is given by restriction maps for inclusions. The rewrite states this and now records the correction in a remark.

## Chapter V: Limits
- Lemma V.7.2 (PDF p. 127) | missing well-powered hypothesis: the proof takes the pullback of the set of all subobjects of a through which h factors, which can be a proper class; counterexample A = Ord^op, G constant to the one-point set, x = * | added well-powered to the statement and inserted a correction remark
- Theorem V.8.1 (PDF pp. 128-129) | missing well-powered hypothesis: the proof takes the intersection of all subobjects of q0; counterexample D = Ord^op with small cogenerating set {0} has all set-wise intersections but no initial object | added well-powered and inserted a correction remark
- Theorem V.8.2 (PDF pp. 129-130) | missing well-powered hypothesis; counterexample A = Ord^op, X = Set, G constant to the one-point set satisfies the limit preservation hypotheses but has no left adjoint | added well-powered, proved (x downarrow G) is well-powered in the proof, and inserted a correction remark
- Exercise V.9.3(a),(b) (PDF pp. 135-136) | says 'left adjoint' where 'right adjoint' is needed: the weakest-topology functor is the right adjoint, the left adjoint is the discrete topology, and a left adjoint sends a limit cone to an initial object | changed both occurrences to right adjoint and inserted a correction remark
- Theorem V.6.3 converse proof (PDF p. 123) | only verifies continuity for a representable functor and omits the solution set condition | supplied S = {d} with y corresponding to 1_d, and inserted a correction remark

## VI. Monads and Algebras
- Section 9, proof of Theorem 6.9 (original PDF p. 158): Mac Lane writes that the two left squares commute 'since f and g are both continuous maps'. Continuity gives only f(\overline{S}) ⊂ \overline{f(S)}; the equality f(\overline{S}) = \overline{f(S)} needed for the commutativity of the power-set squares also needs f closed. The rewrite invokes Lemma 6.2 (X compact, Y Hausdorff, continuous maps are closed) and records the correction in a remark environment.

## VII (Monoids)
- §7.1 Isbell argument (PDF p. 178 / printed 164) | says applying p_2 gives f×g=g | applying p_2 gives g×h=h; corrected with remark explaining the conclusion still yields a contradiction
- §7.5 singular homology (PDF p. 194 / printed 180) | says S_{n+1} is free abelian on singular n-simplices | with n+1↦S_n, S_n is free on singular n-simplices; corrected with remark
- §7.6 degeneracy formula (PDF p. 197 / printed 183) | prints x[x_1|...|x_{i-1}|1|x_i|...] for 0≤i≤n−1, which has undefined x_0 and misses the last slot | corrected to x[x_1|...|x_i|1|x_{i+1}|...] for 0≤i≤n−1, with remark and n=2 check
- §7.6 cross-reference (PDF p. 195 / printed 181) | cites Theorem 5.1 for the universal monoid in §5 | it is Proposition 1 (Proposition 7.5); corrected with remark
- §7.9 Exercise 4 (PDF p. 204 / printed 190) | states P: CGHaus→CGHaus although X^{(*)}I and the pullback use basepoints | corrected to P: CGHaus_*→CGHaus_* with remark

## Chapter VIII: Abelian Categories
- p.196 (VIII.2, matrix components): original prints f_{kj}=p_k f i_j : a_j → c_k, whose indices and types do not fit f: ⊕_k c_k → ⊕_j a_j; corrected to f_{jk}=p_j∘f∘i_k : c_k → a_j and added a Correction to the original remark.
- p.197 (VIII.2, proof of Proposition 4): original prints T(\check{\delta}^a)=\check{\delta}^{Ta} for parallel arrows f_1,f_2:a→a'; the codiagonal in formula (6) has codomain a', so corrected to T(\check{\delta}^{a'})=\check{\delta}^{Ta'} and added a Correction to the original remark.

## Chapter IX — Special Limits (09-special-limits)
- §9.5, Definition 9.5.1 (original p. 222): the universal arrow h:x→e is called 'an arrow of B', but the functor takes values in X and e,x∈X; corrected to X in the rewrite and added a correction remark
- §9.6, tensor-product-over-a-ring paragraph (original p. 226): 'Therefore M is an end precisely when M is A⊗B modulo all ar⊗b−a⊗rb'; the object is a coend and it is the quotient of A⊗B by the subgroup generated by those elements; corrected in the rewrite and added a correction remark

## chapters/10-kan-extensions/chapter.tex
- p. 237 (X.3, after Definition) | original says universal arrows from A^K to all T give a left adjoint to A^K and that ε is the unit of this adjunction | corrected to right adjoint and counit, with a remark
- p. 240, Exercise X.3.2 | original writes η_m = 1_{Km} for the component η_m: M(m,m) -> C(Km,Km) | corrected to η_n(h)=Kh, so η_m(1_m)=1_{Km}, with a remark
- p. 243 (X.4, derived functors example) | original calls the identity map T_* K -> T the unit of the right Ab-Kan extension | corrected to counit, with a remark
- p. 245 (X.5, Lemma proof) | original states naturality for h: m' -> m while the formula uses h: m -> m' | corrected to h: m -> m', with a remark
- p. 247 (X.6, Corollary 3 proof) | original says any functor M -> Ens is a canonical limit of representable functors | clarified as a colimit in Ens^M, equivalently a limit in (Ens^M)^op, with a remark
- p. 249 (X.7, proof of Theorem 2) | original calls ε, Gε, and Hε units of the adjunction or Kan extension in several places | corrected to counits, with a remark

## book/categories-working-mathematician/chapters/11-symmetry-and-braiding/chapter.tex
- p. 252, (2) | prints ρ: ae ≅ e | codomain is a; corrected to ρ_a: a⊗e→a with remark
- p. 257, after Theorem 3.1 | recalls strict as structure maps α, γ, ρ | middle map is the left unit isomorphism λ; corrected to α, λ, ρ with remark
- p. 261, T_n definition | defines B_n as the fundamental group of T_n for ordered n-tuples of distinct points | π_1(T_n) is the pure braid group P_n; B_n is π_1(T_n/S_n), corrected with remark
- p. 261, (2) | braid relation range i=1,…,n−1 | must be i=1,…,n−2; corrected with remark
- p. 262, (5) | S_n transposition braid relation range i=1,…,n−1 | must be i=1,…,n−2; corrected with remark
- p. 264, Joyal–Street proof | passes from strong to strict braided monoidal functors without a justifying step | supplied strictification of strong functors by conjugation with θ_n in a remark
- p. 266, Theorem 2 | calls the induced element 'a braiding (an element in the braid group)' | an element of B_n is a braid; corrected to element of B_n with remark

## Chapter XII: Structures in Categories
- Chapter XII.6, p. 282, diagram (7) | right vertical arrow labeled α*f is drawn downward from ((k*h)*g)*f to (k*(h*g))*f, but α_{k,h,g}*f goes from (k*(h*g))*f to ((k*h)*g)*f | corrected the arrow to point upward in the rewrite and added a Correction to the original remark
- Chapter XII.7, p. 285, spans example | says the pullback with a second span exhibits λ; the identity span on a is a right identity, giving ρ_{a,b}: f*1_a ⇒ f, while λ_{a,b}: 1_b*f ⇒ f uses the identity span on b | corrected to ρ_{a,b} and added a Correction to the original remark
- Chapter XII.8, p. 285, crossed module definition | prints (h^p)^q = h^{pq} together with α(h^p) = p(αh)p^{-1}; with the conjugation h^p = i(p)h i(p)^{-1}, (h^p)^q = h^{qp} | corrected to (h^p)^q = h^{qp}, updated Lean act_mul, and added a Correction to the original remark
- Appendix Foundations, p. 290 | prints hom(a×b,c) ≅ (a,c^b), omitting the second hom | corrected to hom(a×b,c) ≅ hom(a,c^b) and added a Correction to the original remark
- Appendix Foundations, p. 291 | axiom of choice right inverse printed as f∘τ = b instead of f∘τ = 1_b | corrected to 1_b and added a Correction to the original remark

## v0.12: explicit definitions and figures

These entries record corrections to the rewrite, not to Mac Lane's text.

- `frontmatter/notation.tex`: added a "Prerequisites and conventions" section with explicit definitions of sets, functions, relations, groups, rings, fields, modules, vector spaces, matrices, determinants, topological spaces, continuous maps, compactness, Hausdorff spaces, homotopy, tensor products, pointed sets, filters and ultrafilters, each with a located reference.
- Chapter I: defined monoids, groups, rings, modules, matrices and tensor products before use (Examples 1.8, 1.9, 1.10 and Sections 1.7, 1.8); removed the undefined term "semigroup" from Example 1.10; replaced "ringed spaces" by modules over a fixed ring; defined the character group addition pointwise.
- Chapter II: fixed the free-monoid paragraph (removed the undefined $UM$ notation); cited Rotman Example 5.67 for presheaf and germ; recalled Definition 1.3 before restating a directed graph.
- Chapter III: defined the free vector space $V_X$ and cited fields of quotients, complete metric spaces, tensor products and quotient groups.
- Chapter IV: explained "free object" as $F(Ua)$ and cited the field automorphism in the Galois example.
- Chapter V: cited the quotient object definition; cited $p$-adic example terms.
- Chapter VI: removed the forward use of "monoid in a category of endofunctors"; cited free groups and ultrafilters.
- Chapter VII: removed the circular opening sentence on monoidal categories; cited tensor products of abelian groups.
- Chapter VIII: cited modules and quotient modules for the example; added cross-references to submodules.
- Chapter XI: added the symmetric group definition in the Notation chapter.
- Chapter XII: explained "over $C_0$" in the internal diagram definition and cited group actions for crossed modules.
- Added eight TikZ figures in Chapters I, II, III, IV, V, VI, XI and XII; every figure is referenced in the text. Added nine references: Eilenberg–Mac Lane 1945, Awodey 2010, Riehl 2016, Agore 2023, Roman 2017, Borceux 1994, Freyd 1964, Bradley–Bryson–Terilla 2020, and Dummit–Foote 2004.

## v0.13: additional intuitive figures

These entries record additions to the rewrite, not corrections to Mac Lane's text.

- Chapter I: added `fig:monic-epi-cancellation`, a two-panel drawing of left cancellation for monics and right cancellation for epis.
- Chapter II: added `fig:opposite-category`, a category beside its opposite with all arrows reversed, and `fig:comma-category`, an object and a morphism of the comma category $(T\downarrow S)$.
- Chapter III: added `fig:universal-arrow`, the factorization through a universal arrow from an object to a functor.
- Chapter IV: added `fig:adjunction-triangles`, the two triangle identities of an adjunction, and `fig:galois-connection`, the two equivalent inequalities of a Galois connection between preorders.
- Chapter V: added `fig:creates-limits`, the unique lift of a limiting cone under a functor that creates limits.
- Chapter VI: added `fig:t-algebra-laws`, the unit triangle and associativity square of a $T$-algebra.
- Chapter VII: added `fig:simplicial-face-degeneracy`, the face maps $\delta_i^2$ and degeneracy maps $\sigma_i^2$ drawn as maps of finite sets.
- Chapter VIII: added `fig:kernel-cokernel`, the universal properties of kernels and cokernels, and `fig:snake-lemma`, the exact sequence of the snake lemma with its connecting morphism.
- Chapter IX: added `fig:filtered-category`, the two conditions of a filtered category, and `fig:dinatural-hexagon`, the hexagon condition for a dinatural transformation.
- Chapter X: added `fig:kan-extension-universal`, the data and universal factorization of a right Kan extension, and `fig:pointwise-kan-comma`, the comma category whose limit gives the pointwise right Kan extension.
- Chapter XI: added `fig:symmetric-crossing`, the braiding as a crossing and the symmetry law as two canceling crossings.
- Chapter XII: added `fig:internal-category`, the pullback square and structure maps of an internal category, and `fig:two-cell-data`, a 2-cell and its vertical composition.
- Every new figure is referenced in the surrounding text with `Figure~\ref{...}` and has a sentence that explains it. Total figure count: 26 (8 existing, 18 new).

## cross-chapter
- v0.14 (2026-12-19): fixed LaTeX listings Unicode ordering (non-ASCII symbols adjacent to ASCII characters were moved by listings under LuaLaTeX); added a newunicodechar/literate table for all Lean code symbols in style/bookstyle.sty.
