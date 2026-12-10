# Exhaustion of the eight-vortex equilibria by a perturbation through a prescribed point

The 19 physical boxes in **CENTERS** give the complete list, with reflection and relabeling included. Each row, divided by 10¹⁴ and completed by a final zero, specifies a box of radius 10⁻⁹ in the free coordinates in the order x₁,y₁,…,x₈,y₈. The claim is the integer interval **[19,19]**.

This proof fixes any proposed extra solution while perturbing the equations. The perturbation makes that point simple, even if it originally belongs to a whole family. It must then occupy one place in the generic critical-point count. The certified finite and boundary solutions already occupy every place. The argument avoids assuming finiteness of the original critical scheme or classifying all possible degenerations. It uses only one explicitly described family of boundary charts.

**Attribution.** The 19 physical seeds and the inner root seeds come from magnusbjorklof's PR 218342. The global degree argument, the boundary charts and multiplicity count, and the 488 axial and 1,418 nonaxial seeds come from stalkermustang's PR 222750. The finite interval tests in run.py are adapted under Apache-2.0 from that PR, including material from PR 218342. This submission contributes the common point-preserving perturbation, its compatibility with every boundary flag, independent integer-rank enumeration, and a short rational curvature certificate for the twelve double cases. The checker uses only the Python standard library and executes with assertions enabled. [PR 218342](https://github.com/lefttosolve2/open-math-agents/pull/218342) · [PR 222750, pinned proof and certificate](https://github.com/stalkermustang/open-math-agents/tree/e8b87e1b2ae5bdb20e57b339fec02f72875a7673/evidence/physics/relative-equilibria-eight-identical-point-vortices/stalkermustang-1)

## The available degree

Center the eight coordinates. On the centered complex vector space V write D(x) for the product of the 28 differences and B(x,y) for the bilinear pairing Σ xᵢyᵢ. On U ⊂ P(V) × P(V) remove the zeros of D(x)D(y)B. The critical points of Φ=D(x)D(y)/B²⁸ are precisely the labeled complex equilibria modulo reciprocal scaling. Indeed the logarithmic derivatives give f(x)=28y/B and f(y)=28x/B, with fᵢ(x)=Σⱼ≠ᵢ 1/(xᵢ−xⱼ). Fixing B=28 gives the reciprocal equations. Physical points have projective second coordinate equal to the conjugate of the first.

U is smooth of complex dimension twelve. In each factor, divide the differences by one fixed nonzero difference. These ratios and B divided by the product of the two anchor differences embed U as a closed subvariety of a torus: the difference coordinates satisfy affine linear identities and the last coordinate is the graph of a polynomial in the chart coordinates. Huh's theorem therefore counts the simple zeros of a generic torus logarithmic one-form by χ(U). The sign is positive in dimension twelve. [Huh, Theorem 1](https://arxiv.org/abs/1207.0553)

For set partitions P,Q apply Möbius inversion to the two collision arrangements. A block A contributes the weight (−1)^(|A|−1)(|A|−1)!. On the product of the corresponding projective flats the Euler characteristic of B≠0 equals the rank of the restricted pairing. The projection to the first factor has affine-space fibers away from the projectivized left kernel and empty fibers over it. In block coordinates this rank is rank(|A∩C|)−1, because the constant direction splits off the centered pairing. The checker groups the first partition by block-size orbit, enumerates every labeled second partition, and computes ranks over the rationals using integer row operations. The resulting generic degree is 70,732,080.

## A deformation through any proposed extra solution

Let p be any critical point not among the certified finite points. On each projective factor use the collision-free affine chart in which labels 0 and 1 are at 0 and 1. Subtracting the first coordinate and dividing by the difference of the two anchors implements this chart on centered projective configurations. Let a be the value at p of a free coordinate w. Then a≠0,1. On edges 01, 1k, k0 of its triangle give the logarithmic weight variations −1, 1−a, a. The total is zero and the resulting form in the chart is

\[
 \left(\frac{1-a}{w-1}+\frac{a}{w}\right)dw
 =\frac{w-a}{w(w-1)}\,dw .
\]

It vanishes at p and its derivative there is 1/[a(a−1)]. The twelve triangles, six in each factor, differentiate in distinct coordinates. Weigh them by cⱼ=tʲ for j=0,…,11, giving a form θ. For t≠0 its Jacobian D at p is an invertible diagonal matrix. If A is the Jacobian of the original logarithmic equations, det(A+sD) has nonzero leading coefficient det D. Thus p is a simple zero of the perturbed form d log Φ+sθ for every sufficiently small nonzero complex s. The perturbation need not preserve physical conjugation: the contradiction will count complex zeros.

There is one further requirement on t. In the boundary charts below, the derivative of the logarithmic residue is the sum of the second-factor weights across its column cut minus the first-factor weights within its row cut, with the factors exchanged for the opposite orientation. At a proper binary cut there is an anchor triangle that straddles the cut. If both anchors are on one side choose a free label on the other; if they are separated any free label works. A straddling triangle has exactly one internal edge, and its weight is one of −1, 1−a, a, all nonzero. Its cross-cut total is the negative of that weight. Contributions from different fan coordinates have distinct powers of t, also across the two factors. The residue derivative for each of the 1,120 flags is consequently a nonzero polynomial in t. Choose t outside the union of their finite zero sets and {0}. This single θ simultaneously fixes p and activates all of the boundary charts. In each factor its sum of weights is zero, so the two deformed total edge weights remain 28 and the same projective normalization applies.

## The boundary zeros

Here is the local input and its specialization to this perturbation. For a flag with rows of sizes 2 and 6 and columns of sizes 4 and 4, with intersections (1,1) and (3,3), write x=a+h u and y=b/h+v. The row constants a are 3/4,−1/4; the column constants b are 1/2,−1/2. Fix the difference of row means to one and order the columns once. The components of u sum to zero in each row, and those of v sum to zero in each column. Work near an inner root with distinct entries within each block. This is a local gauge chart for h≠0.

For the balanced deformed weights the affine potential is x·y minus the weighted logarithms of all differences in both factors. Its scale stationarity imposes B=28; the reciprocal scaling is removed by the gauge. Locally the potential is L(s) log h plus an analytic function of h,u,v,s. The only possible polar term a·b/h is zero. At s=0 the residue L(0) is zero since both the within-row and the cross-column count is 16. The construction above gives L'(0)≠0 in each chosen flag.

At h=s=0 the inner potential, up to a constant, is b·u+a·v minus the logs of the within-row u-differences and within-column v-differences. Its centered Hessian H at a real inner root is a direct sum of positive graph Laplacians with edge weights 1/(zᵢ−zⱼ)², restricted to the zero-sum subspaces. This is invertible. The rational seeds in the checker give actual real roots: in a centered ball of radius R=10⁻⁶ and diameter bound d in one block of size n, the Hessian is at least n/d². The seed residual in Euclidean norm is strictly below nR/d². Minimizing on the closed ball puts a zero in its interior, and strict convexity gives uniqueness. The 2-site row is exact at +1,−1. We need existence only for the chambers represented by the supplied seeds. The complex implicit-function theorem eliminates the twelve inner coordinates. With A*(h,s) the reduced analytic part, the remaining equation is

\[
 L(s)+h\,\partial_h A_*(h,s)=0 .
\]

At s=0 the first derivative of A* at zero is u·v. Linear cross-block log terms vanish by the block centering. Its second derivative equals C−gᵀH⁻¹g, where g is the inner gradient of u·v and C is the sum of (uᵢ−uⱼ)² over cross-row pairs plus (vᵢ−vⱼ)² over cross-column pairs. This follows by differentiating the inner stationary equations; the cross-block differences of the normalized large coordinates are ±1.

Of the 72 reduced assignments, the checker proves u·v≠0 in 60 by the seed error R Σ(|uᵢ|+|vᵢ|+R). In the other 12 it is exactly zero: each six-site load order is invariant under reversal and negation, so uniqueness on the centered chamber forces the coordinates to be opposite in pairs. The two columns assign equal v to those opposite u, including the small row. For these twelve cases the checker certifies A*″(0,0)<−19. It uses explicit integer test vectors with entries 0,1,2. For a centered vector t, gᵀH⁻¹g ≥ (g·t)²/(tᵀHt) by Cauchy–Schwarz. The numerator is bounded below using the load error and the denominator above by replacing each separation with its lower bound. Omitting the nonnegative small-row correction is safe. Thus the reduced scalar equation has order exactly one in the first 60 cases and exactly two in the other 12.

On a sufficiently small circle in h, preservation of the number of complex zeros with multiplicity gives at least that many nearby zeros for every sufficiently small nonzero s. They lie at h≠0 since L(s)≠0, and they are isolated since the inner Jacobian is invertible. The circle and the range of s can be chosen for the finitely many charts simultaneously. For one orientation choose the two-member row and the three large-row members in the column of its smaller labeled member. This gives 28·20 flags, doubled by factor exchange. Once the two triples of x-labels have been put in canonical order, the two column assignments give the 72 types just tested, including both six-row orders. Restoring those labels gives (3!)² copies per type. Different flags have different projective block limits; the normalized inner data separate the copies within a flag. The boundary contribution is therefore at least 1,120·36·(60+2·12)=3,386,880.

## Finite roots and exhaustion

The finite interval tests are adapted from the pinned certificates. All deciding interval bounds use outward-rounded integers or exact fractions. A real or complex floating-point inverse is only a proposal, rounded to rationals and tested by the contraction inequality. No random starts or equation solving are needed during the replay.

* Physical roots: fix the angular multiplier to one and y₈=0 with x₈>0. Zero torque recovers the omitted equation. The seed Jacobian, separation bound, rational preconditioner and 10⁻⁹ box give a strict contraction. For example, each third partial of −log|z| has modulus at most 2/|z|³, and all pair separations on these boxes exceed 1/2. This gives a Jacobian variation bound below 10,000 times the box radius in maximum row norm. The contracted 15-dimensional real slice has invertible derivative, hence its complexification is locally isolated as well. The 19 certified minimum squared-distance intervals are disjoint. Testing the image of one nonzero anchor bounds each rotation stabilizer and detects a chiral orbit. With both orientations counted when required, the lower bound is 595,440 labeled projective points.
* Nonphysical roots: set two labeled first-factor coordinates to 0 and 1, set w=f(z) and solve six rows of f(w)−z+mean(z)=0. The remaining rows follow from the sum and the pairing with w; the two omitted w entries are distinct. The axial boxes give 488 ordered real roots and exclude positive affine proportionality of w to z, as required for physical collinearity. A labeled line configuration has at most two ordered realizations in this chart, giving at least 488·8!/2=9,838,080 nonphysical labeled points. In each of the 1,418 nonaxial boxes the code excludes projective proportionality of w to the conjugate of z. It separates their first-factor affine shapes through the scale-invariant fourth moment and then, as needed, all ordered anchor images. An upper bound d on each affine stabilizer gives at least floor(8!/d) labeled points. Together these give another 56,911,680. All three groups are disjoint. [Finite root data and detailed local error analysis](https://github.com/stalkermustang/open-math-agents/tree/e8b87e1b2ae5bdb20e57b339fec02f72875a7673/evidence/physics/relative-equilibria-eight-identical-point-vortices/stalkermustang-1)

These known isolated finite zeros persist with their multiplicities in disjoint neighborhoods under small holomorphic perturbations. Choose the neighborhoods to exclude the proposed point p. The selected boundary zeros approach the deleted boundary as s→0 and are disjoint from all these neighborhoods and from p. Fix one sufficiently small nonzero s. Now make a second, arbitrarily small *generic* torus logarithmic perturbation. Local conservation of the multiplicity of an isolated holomorphic zero preserves at least the number already counted, including the newly simple p. Huh's count allows exactly 70,732,080 generic zeros. But

\[
3{,}386{,}880+9{,}838{,}080+56{,}911{,}680+595{,}440
=70{,}732{,}080 .
\]

An additional p would force at least 70,732,081. Consequently the 19 physical boxes exhaust all physical equivalence classes. The argument applies even to a point on a hypothesized positive-dimensional component. No count of the *entire* boundary of the equal-weight variety is needed; the listed charts alone spend the required part of the degree.

Run **python3 -IB run.py**. The first JSON line reports the counts and the last line returns the exact interval. The local rational replay gave [19,19]. The full analytic argument is given above; the point-preserving local algebra was also checked in Lean 4.33.1.

<details>
<summary>Lean verification of the pointed perturbation algebra</summary>

```lean
import Mathlib

namespace VortexPersistence

open Polynomial Matrix
open scoped BigOperators

noncomputable def fan (a w : ℂ) : ℂ := (1-a)/(w-1) + a/w

theorem fan_closedForm {a w : ℂ} (h0 : w ≠ 0) (h1 : w ≠ 1) :
    fan a w = (w-a)/(w*(w-1)) := by
  unfold fan
  field_simp [h0, sub_ne_zero.mpr h1]
  ring

theorem fan_zero {a : ℂ} (h0 : a ≠ 0) (h1 : a ≠ 1) : fan a a = 0 := by
  simp [fan_closedForm h0 h1]

theorem fan_derivative {a : ℂ} (h0 : a ≠ 0) (h1 : a ≠ 1) :
    HasDerivAt (fan a) (1/(a*(a-1))) a := by
  have ha := sub_ne_zero.mpr h1
  have h := ((hasDerivAt_const a (1-a)).div ((hasDerivAt_id a).sub_const 1) ha).add
    ((hasDerivAt_const a a).div (hasDerivAt_id a) h0)
  apply h.congr_deriv
  dsimp
  field_simp [h0, ha]
  ring

theorem fan_det_ne {n : ℕ} (a c : Fin n → ℂ) (h0 : ∀ i, a i ≠ 0)
    (h1 : ∀ i, a i ≠ 1) (hc : ∀ i, c i ≠ 0) :
    (diagonal (fun i => c i / (a i*(a i-1)))).det ≠ 0 := by
  rw [det_diagonal]
  exact Finset.prod_ne_zero_iff.mpr fun i _ =>
    div_ne_zero (hc i) (mul_ne_zero (h0 i) (sub_ne_zero.mpr (h1 i)))

def internalWeight (a : ℂ) (u v w : Bool) : ℂ :=
  (if u = v then -1 else 0) + (if v = w then 1-a else 0) + (if w = u then a else 0)

theorem cut_ne_zero {a : ℂ} (h0 : a ≠ 0) (h1 : a ≠ 1)
    (u v w : Bool) (hc : ¬ (u = v ∧ v = w)) : internalWeight a u v w ≠ 0 := by
  cases u <;> cases v <;> cases w <;> simp_all [internalWeight, sub_ne_zero, Ne.symm h1]

theorem one_triangle_hits (a : Fin 6 → ℂ) (h0 : ∀ i, a i ≠ 0) (h1 : ∀ i, a i ≠ 1)
    (u v : Bool) (w : Fin 6 → Bool) (split : ¬ (u=v ∧ ∀ i, v=w i)) :
    ∃ i, internalWeight (a i) u v (w i) ≠ 0 := by
  by_cases huv : u=v
  · have hn : ¬ ∀ i, v=w i := fun h => split ⟨huv,h⟩
    obtain ⟨i,hi⟩ := not_forall.mp hn
    exact ⟨i,cut_ne_zero (h0 i) (h1 i) u v (w i) (fun h => hi h.2)⟩
  · exact ⟨0,cut_ne_zero (h0 0) (h1 0) u v (w 0) (fun h => huv h.1)⟩

noncomputable def residuePoly {n : ℕ} (w : Fin n → ℂ) : Polynomial ℂ :=
  ∑ i, Polynomial.monomial i.val (w i)

theorem coeff_residue {n : ℕ} (w : Fin n → ℂ) (j : Fin n) :
    (residuePoly w).coeff j.val = w j := by
  classical
  rw [residuePoly, finsetSum_coeff]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [coeff_monomial, Fin.val_ne_of_ne hij]
  · simp

theorem finite_bad_residues {n : ℕ} {ι : Type*} [Fintype ι]
    (weights : ι → Fin n → ℂ) (hw : ∀ f, ∃ i, weights f i ≠ 0) :
    Set.Finite {t : ℂ | ∃ f, (residuePoly (weights f)).eval t = 0} := by
  classical
  have hpoly (f : ι) : residuePoly (weights f) ≠ 0 := by
    obtain ⟨i,hi⟩ := hw f
    intro hz
    exact hi (by rw [← coeff_residue (weights f) i, hz, coeff_zero])
  have hs (f : ι) := Polynomial.finite_setOfPred_isRoot (hpoly f)
  simpa only [Set.ofPred_exists, Polynomial.IsRoot.def] using Set.finite_iUnion hs

theorem eval_residue {n : ℕ} (w : Fin n → ℂ) (t : ℂ) :
    (residuePoly w).eval t = ∑ i, w i * t^i.val := by
  classical
  simp [residuePoly, Polynomial.eval_finsetSum, Polynomial.eval_monomial]

theorem simultaneous_choice {n : ℕ} {ι : Type*} [Fintype ι]
    (weights : ι → Fin n → ℂ) (hw : ∀ f, ∃ i, weights f i ≠ 0) :
    ∃ t : ℂ, t ≠ 0 ∧ ∀ f, ∑ i, weights f i * t^i.val ≠ 0 := by
  classical
  have hf := (finite_bad_residues weights hw).insert 0
  obtain ⟨t, ht⟩ := hf.exists_notMem
  refine ⟨t, fun hz => ht (by simp [hz]), ?_⟩
  intro f hz
  exact ht (Set.mem_insert_of_mem _ ⟨f, by rwa [eval_residue]⟩)

theorem finite_bad_pencil {n : ℕ} (A D : Matrix (Fin n) (Fin n) ℂ)
    (hD : D.det ≠ 0) : Set.Finite {s : ℂ | (A + s • D).det = 0} := by
  classical
  let M := -(D⁻¹ * A)
  have he (s : ℂ) : A + s • D = D * (Matrix.scalar (Fin n) s - M) := by
    simp [M, Matrix.scalar_apply, Matrix.mul_add,
       ← Matrix.mul_assoc, Matrix.mul_nonsing_inv D (isUnit_iff_ne_zero.mpr hD),
      add_comm]
    ext i j
    simp [mul_comm]
  apply (Polynomial.finite_setOfPred_isRoot (Matrix.charpoly_monic M).ne_zero).subset
  intro s hs
  change (A + s • D).det = 0 at hs
  change M.charpoly.eval s = 0
  rw [Matrix.eval_charpoly]
  rw [he, Matrix.det_mul] at hs
  exact (mul_eq_zero.mp hs).resolve_left hD

open Filter
open scoped Topology

theorem simultaneous_persistence {ι : Type*} [Fintype ι]
    (a : Fin 12 → ℂ) (h0 : ∀ i, a i ≠ 0) (h1 : ∀ i, a i ≠ 1)
    (weights : ι → Fin 12 → ℂ) (hw : ∀ f, ∃ i, weights f i ≠ 0)
    (A : Matrix (Fin 12) (Fin 12) ℂ) :
    ∃ t : ℂ, t ≠ 0 ∧ (∀ f, ∑ i, weights f i * t^i.val ≠ 0) ∧
      ∀ᶠ s in 𝓝[≠] (0 : ℂ),
        (A + s • diagonal (fun i => t^i.val / (a i*(a i-1)))).det ≠ 0 := by
  obtain ⟨t,ht,hw'⟩ := simultaneous_choice weights hw
  refine ⟨t, ht, hw', ?_⟩
  have hd := fan_det_ne a (fun i => t^i.val) h0 h1 (fun _ => pow_ne_zero _ ht)
  exact (finite_bad_pencil A _ hd).eventually_cofinite_notMem.filter_mono (nhdsNE_le_cofinite 0)

end VortexPersistence
```

</details>
