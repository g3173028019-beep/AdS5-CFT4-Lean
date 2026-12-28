import Mathlib.Analysis.SpecialFunctions.Bernstein
/-! Exact binomial filter on x∈[0,1], the positive radial transfer
coordinate x=e^(-h E). A step separated from the spectral support by δ
is approximated with a rigorous uniform error from the true Bernstein
variance, without summing or approximating an unspecified spectrum. -/
noncomputable section
namespace AdS5CFT4.SUSY.RadialSpectralInverse
open Filter BigOperators Set Real
open scoped unitInterval Classical

def highIndices(n:ℕ)(c:ℝ):Finset (Fin (n+1)):=
  Finset.univ.filter (fun k=>c≤(bernstein.z k:ℝ))

def lowIndices(n:ℕ)(c:ℝ):Finset (Fin (n+1)):=
  Finset.univ.filter (fun k=>¬c≤(bernstein.z k:ℝ))

def highFilter(n:ℕ)(c:ℝ)(x:I):ℝ:=∑k∈highIndices n c,bernstein n k x

def lowFilter(n:ℕ)(c:ℝ)(x:I):ℝ:=∑k∈lowIndices n c,bernstein n k x

lemma filter_partition(n:ℕ)(c:ℝ)(x:I):highFilter n c x+lowFilter n c x=1:=by
  unfold highFilter lowFilter highIndices lowIndices
  rw [Finset.sum_filter_add_sum_filter_not,bernstein.probability]

lemma high_filter_nonneg(n:ℕ)(c:ℝ)(x:I):0≤highFilter n c x:=Finset.sum_nonneg fun k _=>bernstein_nonneg
lemma low_filter_nonneg(n:ℕ)(c:ℝ)(x:I):0≤lowFilter n c x:=Finset.sum_nonneg fun k _=>bernstein_nonneg

lemma high_filter_le_one(n:ℕ)(c:ℝ)(x:I):highFilter n c x≤1:=by
  linarith [filter_partition n c x,low_filter_nonneg n c x]

lemma bernstein_bad_mass(n:ℕ)(n0:n≠0)(δ:ℝ)(D:0<δ)(x:I)
    (s:Finset (Fin (n+1)))(S:∀k∈s,δ^2≤((x:ℝ)-(bernstein.z k:ℝ))^2):
    ∑k∈s,bernstein n k x≤1/(4*(n:ℝ)*δ^2):=by
  have N:0<(n:ℝ):=by exact_mod_cast Nat.pos_of_ne_zero n0
  have Q:δ^2*(∑k∈s,bernstein n k x)≤((x:ℝ)*(1-x))/(n:ℝ):=by
    rw [Finset.mul_sum,←bernstein.variance n0 x]
    calc
      _≤∑k∈s,((x:ℝ)-(bernstein.z k:ℝ))^2*bernstein n k x:=by
        apply Finset.sum_le_sum
        intro k hk
        exact mul_le_mul_of_nonneg_right (S k hk) bernstein_nonneg
      _≤_:=Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _=>by positivity
  have B:(x:ℝ)*(1-x)≤1/4:=by nlinarith [sq_nonneg ((x:ℝ)-1/2)]
  have E:=Q.trans (div_le_div_of_nonneg_right B N.le)
  apply (le_div_iff₀ (by positivity:0<4*(n:ℝ)*δ^2)).mpr
  have G:δ^2*(∑k∈s,bernstein n k x)*(n:ℝ)≤1/4:=(le_div_iff₀ N).mp E
  nlinarith

theorem actual_high_filter_below(n:ℕ)(n0:n≠0)(c δ:ℝ)(D:0<δ)(x:I)(X:(x:ℝ)≤c-δ):
    highFilter n c x≤1/(4*(n:ℝ)*δ^2):=by
  apply bernstein_bad_mass n n0 δ D x
  intro k hk
  have C:c≤(bernstein.z k:ℝ):=(Finset.mem_filter.mp hk).2
  nlinarith [sq_nonneg ((bernstein.z k:ℝ)-(x:ℝ)-δ)]

theorem actual_high_filter_above(n:ℕ)(n0:n≠0)(c δ:ℝ)(D:0<δ)(x:I)(X:c+δ≤(x:ℝ)):
    1-highFilter n c x≤1/(4*(n:ℝ)*δ^2):=by
  rw [show 1-highFilter n c x=lowFilter n c x by linarith [filter_partition n c x]]
  apply bernstein_bad_mass n n0 δ D x
  intro k hk
  have C:¬c≤(bernstein.z k:ℝ):=(Finset.mem_filter.mp hk).2
  nlinarith [sq_nonneg ((x:ℝ)-(bernstein.z k:ℝ)-δ),le_of_lt (lt_of_not_ge C)]

#print axioms bernstein_bad_mass
#print axioms actual_high_filter_below
#print axioms actual_high_filter_above
end AdS5CFT4.SUSY.RadialSpectralInverse
