import AdS5CFT4.Localization.RankThetaPoissonDom
/-! # Exact horizontal zero row of the original finite-rank theta lift
Perform the actual one-dimensional Gaussian Poisson sum with the original
signed Jacobi kernel, using separately proved absolute integral sums.
The original zero-vector integral, not an ad hoc constant, enters the
Poisson partner. The inversion is an independently verified identity.
-/
noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology
namespace AdS5CFT4.Localization.RankTheta
open DGWRankLattice DGWRankPolynomial

def axis(n:ℕ)(y:ℝ):ℝ:=periodize n y 0 0
def radialMass(n:ℕ):ℝ:=∫t in Ioi (0:ℝ),B n t
abbrev V:=DGWRankBorelDictionary.V

theorem pointwise(n:ℕ){y t:ℝ}(Y:0<y)(T:0<t):
    (∑'d:ℤ,plain n y d t)=sqrt y*∑'d:ℤ,dual n y d t:=by
  have P:=Real.tsum_exp_neg_mul_int_sq (div_pos T Y)
  have F(d:ℤ):plain n y d t=B n t*exp (-π*(t/y)*(d:ℝ)^2):=by unfold plain;congr 2;ring
  have D(d:ℤ):dual n y d t=B n t/sqrt t*exp (-π/(t/y)*(d:ℝ)^2):=by
    unfold dual
    congr 2
    field_simp [T.ne',Y.ne'] <;>ring
  simp_rw [F,D]
  rw [tsum_mul_left,tsum_mul_left,P,←sqrt_eq_rpow,sqrt_div T.le,one_div_div]
  ring

theorem V_sum{n:ℕ}(N:2≤n){y:ℝ}(Y:0<y):Summable (fun d:ℤ↦V n (π*y*(d:ℝ)^2)):=by
  have G:=(norm_sums N Y).2.of_norm_bounded (f:=fun d:ℤ↦∫t,direct n y d t ∂posm)
    (fun d↦norm_integral_le_integral_norm _)
  exact G

theorem V_zero{n:ℕ}(N:2≤n):V n 0=0:=by
  obtain ⟨m,rfl⟩:∃m:ℕ,n=m+2:=⟨n-2,by omega⟩
  unfold V DGWRankBorelDictionary.V
  simpa using GapRank.jacobi_half_zero m

theorem horizontal{n:ℕ}(N:2≤n){y:ℝ}(Y:0<y):
    radialMass n+axis n y=sqrt y*∑'d:ℤ,V n (π*y*(d:ℝ)^2):=by
  have ⟨P,Q⟩:=norm_sums N Y
  have S:Summable (fun d:ℤ↦∫t,‖dual n y d t‖ ∂posm):=by simpa only [same_norm N] using Q
  have F(d:ℤ):(∫t,plain n y d t ∂posm)=(if d=0 then radialMass n else 0)+rankCell n (π/y*(d:ℝ)^2):=by
    by_cases D:d=0
    · subst d
      simp [plain,rankCell,radialMass,posm]
    · have E:(d:ℝ)≠0:=by exact_mod_cast D
      simp [D,rankCell,(by positivity:0<π/y*(d:ℝ)^2).ne',plain,posm]
  have A:Summable (fun d:ℤ↦rankCell n (π/y*(d:ℝ)^2)):=by
    have G:=(P.of_norm_bounded (f:=fun d:ℤ↦∫t,plain n y d t ∂posm) (fun _↦norm_integral_le_integral_norm _)).sub
      (hasSum_ite_eq (0:ℤ) (radialMass n)).summable
    exact G.congr (fun d↦by rw [F];abel)
  have L:(∑'d:ℤ,∫t,plain n y d t ∂posm)=radialMass n+axis n y:=by
    simp_rw [F]
    rw [Summable.tsum_add (hasSum_ite_eq _ _).summable A,tsum_ite_eq]
    simp [axis,periodize,w]
  rw [←L,integral_tsum_of_summable_integral_norm (plain_i N Y) P]
  calc
    _=∫t,sqrt y*∑'d:ℤ,dual n y d t ∂posm:=setIntegral_congr_fun measurableSet_Ioi (fun t T↦pointwise n Y T)
    _=_:=by
      rw [integral_const_mul,←integral_tsum_of_summable_integral_norm (fun d↦(other_i N Y d).1) S]
      simp_rw [same N]
      rfl

#print axioms horizontal
end AdS5CFT4.Localization.RankTheta
