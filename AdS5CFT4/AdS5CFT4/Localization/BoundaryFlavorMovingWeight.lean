import AdS5CFT4.Localization.BoundaryFlavorSinhc
import AdS5CFT4.Localization.BoundaryMatterLargeFlavorSlope
import AdS5CFT4.Localization.MassRadius
/-! Both moving factors of the actual rescaled non-Abelian
hemisphere with q fundamental hypers. The rational Vandermonde
times the hyperbolic Weyl factor becomes the ordinary Gaussian
Weyl weight times the positive regularized root correction.
A fixed exponential linear envelope controls the latter. -/
noncomputable section
open Real Filter Finset MeasureTheory Set
open scoped Topology
namespace AdS5CFT4.Localization.BoundaryFlavor
open MassLinear MassRadius
def roots{N:ℕ}(a:ℝ)(q:ℕ)(x:cartan N):ℝ:=
  ∏i:Fin N,∏j∈Finset.Ioi i,sinhc (a*(x j-x i)/sqrt q)
def matter{N:ℕ}(a:ℝ)(q:ℕ)(x:cartan N):ℝ:=
  ∏i:Fin N,BoundaryMatter.flavorWeight q a (x i)
def weight{N:ℕ}(a:ℝ)(q:ℕ)(x:cartan N):ℝ:=roots a q x*matter a q x

theorem roots_pos{N:ℕ}(a:ℝ)(q:ℕ)(x:cartan N):0<roots a q x:=by
  unfold roots
  exact prod_pos (fun i _↦prod_pos (fun j _↦sinhc_pos _))
theorem matter_pos{N:ℕ}(a:ℝ)(q:ℕ)(x:cartan N):0 < matter a q x:=by
  unfold matter
  exact prod_pos (fun i _↦BoundaryMatter.flavorWeight_pos _ _ _)
theorem matter_le{N:ℕ}(a:ℝ)(q:ℕ)(x:cartan N):matter a q x≤1:=by
  unfold matter
  exact prod_le_one₀ (fun i _↦(BoundaryMatter.flavorWeight_pos _ _ _).le)
    (fun i _↦BoundaryMatter.flavorWeight_le _ _ _)
theorem gap_bound{N:ℕ}(x:cartan N)(i j:Fin N):|x j-x i|≤2*size x:=
  (abs_sub _ _).trans (by linarith [coord_le x j,coord_le x i])
theorem root_bound{N:ℕ}(a:ℝ){q:ℕ}(Q:0<q)(x:cartan N)(i j:Fin N):
    sinhc (a*(x j-x i)/sqrt q)≤exp (2*|a| *size x):=by
  refine (sinhc_bound _).trans (exp_le_exp.mpr ?_)
  have H:(1:ℝ)≤q:=by exact_mod_cast Q
  have Z:1 ≤ sqrt (q:ℝ):=by simpa using Real.sqrt_le_sqrt H
  rw [abs_div,abs_of_nonneg (sqrt_nonneg _),abs_mul]
  calc
    _≤ |a| *|x j-x i| :=div_le_self (by positivity) Z
    _≤ |a| *(2*size x):=mul_le_mul_of_nonneg_left (gap_bound x i j) (abs_nonneg a)
    _ = _ :=by ring
theorem roots_bound{N:ℕ}(a:ℝ){q:ℕ}(Q:0<q)(x:cartan N):
    roots a q x≤exp (2*|a| *(N:ℝ)^2*size x):=by
  let c:=exp (2*|a| *size x)
  have C:1≤c:=one_le_exp (by positivity [size_nonneg x])
  have E(i:Fin N):(∏j∈Finset.Ioi i,sinhc (a*(x j-x i)/sqrt q))≤c^N:=by
    calc
      _≤∏j∈Finset.Ioi i,c:=prod_le_prod₀ (fun _ _↦(sinhc_pos _).le) (fun j _↦root_bound a Q x i j)
      _≤∏j:Fin N,c:=prod_le_prod_of_subset_of_one_le₀ (subset_univ _) (fun _ _↦(exp_pos _).le) (fun _ _ _↦C)
      _=_:=by simp
  unfold roots
  calc
    _ ≤ ∏i:Fin N,c^N :=prod_le_prod₀ (fun i _↦prod_nonneg fun _ _↦(sinhc_pos _).le) (fun i _↦E i)
    _ = _ :=by
      simp only [prod_const,card_univ,Fintype.card_fin,←pow_mul,c,←exp_natCast_mul]
      push_cast
      congr 1
      ring
theorem weight_bound{N:ℕ}(a:ℝ){q:ℕ}(Q:0<q)(x:cartan N):
    |weight a q x|≤exp (2*|a| *(N:ℝ)^2*size x):=by
  unfold weight
  rw [abs_of_pos (mul_pos (roots_pos _ _ _) (matter_pos _ _ _))]
  exact (mul_le_of_le_one_right (roots_pos _ _ _).le (matter_le _ _ _)).trans (roots_bound a Q x)

theorem roots_limit{N:ℕ}(a:ℝ)(x:cartan N):
    Tendsto (fun q:ℕ↦roots a q x) atTop (𝓝 1):=by
  unfold roots
  have T (i j:Fin N):Tendsto (fun q:ℕ↦sinhc (a*(x j-x i)/sqrt q)) atTop (𝓝 1):=
    sinhc_at_zero.comp (tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
  convert tendsto_finsetProd (univ:Finset (Fin N)) (fun i _↦tendsto_finsetProd (Finset.Ioi i) (fun j _↦T i j)) using 1
  simp
theorem matter_limit{N:ℕ}(a:ℝ)(x:cartan N):
    Tendsto (fun q:ℕ↦matter a q x) atTop (𝓝 (exp (-a^2*R x/2))):=by
  unfold matter
  have T:=tendsto_finsetProd (univ:Finset (Fin N)) (fun i _↦BoundaryMatter.flavor_point a (x i))
  rw [←exp_sum] at T
  convert T using 2
  congr 1
  unfold R
  rw [mul_sum,sum_div]
  apply sum_congr rfl
  intro i _
  ring
theorem weight_limit{N:ℕ}(a:ℝ)(x:cartan N):
    Tendsto (fun q:ℕ↦weight a q x) atTop (𝓝 (exp (-a^2*R x/2))):=by
  simpa [weight] using (roots_limit a x).mul (matter_limit a x)
theorem roots_meas(N:ℕ)(a:ℝ)(q:ℕ):Measurable (roots (N:=N) a q):=by
  unfold roots
  exact Finset.measurable_prod _ (fun i _↦Finset.measurable_prod _ (fun j _↦sinhc_meas.comp (by fun_prop)))
theorem weight_meas(N:ℕ)(a:ℝ)(q:ℕ):Measurable (weight (N:=N) a q):=by
  have T:Measurable (matter (N:=N) a q):=by
    unfold matter BoundaryMatter.flavorWeight
    fun_prop
  exact (roots_meas N a q).mul T
#print axioms weight_bound
#print axioms weight_limit
end AdS5CFT4.Localization.BoundaryFlavor
