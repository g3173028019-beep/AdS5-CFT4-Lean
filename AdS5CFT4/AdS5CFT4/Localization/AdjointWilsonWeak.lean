import AdS5CFT4.Localization.AdjointWilsonMeasure
import Mathlib.Analysis.Calculus.Taylor
/-! # Actual finite-N physical weak coupling of the adjoint loop
The measured quadratic root sum is precisely the same original
Weyl moment as the already checked ordered eigenvalue gap observable.
The zero-source log cumulant is therefore 2N. The physical source
t=√λ/(2√N) and actual Taylor remainder give log W_adj/λ→1/4
for every N≥2, retaining the N²−1 normalization. This is an honest
one-sided weak limit of the protected finite-rank Gaussian loop.
-/
open Real MeasureTheory ProbabilityTheory Finset Set Filter
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.AdjointWilsonWeak
open AdjointWilsonWeights AdjointWilsonMeasure MassPairs
variable (N:ℕ) [NeZero N]

theorem first_moment:AdjointWilsonMeasure.moment N 1=0:=by
  rw [moment_eq]
  simp_rw [pow_one,first,integral_zero]

theorem second_moment:AdjointWilsonMeasure.moment N 2=
    2*(N:ℝ)*((N:ℝ)^2-1)*partition N:=by
  rw [moment_eq]
  simp_rw [erase_zero N _ (by decide : 0<2),Fintype.sum_prod_type]
  have E: (∫x:cartan N,∑i:Fin N,∑j:Fin N,weight N (i,j) x^2 ∂weylMeasure N)=P N 2*partition N:=by
    unfold P pair weight
    field_simp [(partition_pos N).ne']
  rw [E,measured_pair_two (Nat.pos_of_ne_zero (NeZero.ne N))]

theorem normal_pos (N0:2≤N):0<((N:ℝ)^2-1)*partition N:=by
  apply mul_pos _ (partition_pos N)
  have H:(2:ℝ)≤N:=by exact_mod_cast N0
  nlinarith [sq_nonneg ((N:ℝ)-2)]

theorem measure_nonzero(N0:2≤N):adjMeasure N≠0:=by
  intro H
  have E:=mgf_zero N
  rw [H] at E
  simp only [mgf,integral_zero_measure] at E
  exact (normal_pos N N0).ne' E.symm

theorem positive(N0:2≤N)(t:ℝ):0<AdjointWilsonMeasure.wilson N t:=by
  have H:t∈integrableExpSet (fun z:ℝ ↦z) (adjMeasure N):=by rw [exp_all];simp
  have M:=mgf_pos' (measure_nonzero N N0) H
  rw [measured_mgf N N0] at M
  exact pos_of_mul_pos_left M (normal_pos N N0).le

def loggen(t:ℝ):ℝ:=cgf (fun z:ℝ ↦z) (adjMeasure N) t

theorem smooth:ContDiff ℝ 2 (loggen N):=by
  apply contDiff_iff_contDiffAt.2
  intro t
  have H:t∈interior (integrableExpSet (fun z:ℝ ↦z) (adjMeasure N)):=by rw [exp_all];simp
  exact (analyticAt_cgf H).contDiffAt

theorem first_log:deriv (loggen N) 0=0:=by
  unfold loggen
  have H:(0:ℝ)∈interior (integrableExpSet (fun z:ℝ ↦z) (adjMeasure N)):=by rw [exp_all];simp
  rw [deriv_cgf_zero H]
  have E:(∫z:ℝ,z ∂adjMeasure N)=AdjointWilsonMeasure.moment N 1:=by simp [AdjointWilsonMeasure.moment]
  rw [E,first_moment,zero_div]

theorem second_log(N0:2≤N):iteratedDeriv 2 (loggen N) 0=2*N:=by
  unfold loggen
  have H:(0:ℝ)∈interior (integrableExpSet (fun z:ℝ ↦z) (adjMeasure N)):=by rw [exp_all];simp
  rw [iteratedDeriv_two_cgf H,show deriv (cgf (fun z:ℝ ↦z) (adjMeasure N)) 0=0 from first_log N]
  simp only [zero_mul,exp_zero,mul_one,zero_pow (by decide : 2≠0),sub_zero]
  change AdjointWilsonMeasure.moment N 2 /mgf (fun z:ℝ ↦z) (adjMeasure N) 0=_
  rw [second_moment,mgf_zero]
  rw [mul_assoc (2*(N:ℝ)),mul_div_cancel_right₀ _ (normal_pos N N0).ne']

theorem log_charged(N0:2≤N)(t:ℝ):
    log (AdjointWilsonMeasure.wilson N t)=loggen N t-loggen N 0:=by
  unfold loggen cgf
  rw [measured_mgf N N0,mgf_zero,log_mul (positive N N0 t).ne' (normal_pos N N0).ne']
  ring

theorem taylor_polynomial(N0:2≤N)(t:ℝ):
    taylorWithinEval (loggen N) 2 univ 0 t=loggen N 0+(N:ℝ)*t^2:=by
  rw [taylor_within_apply]
  simp only [iteratedDerivWithin_univ,sum_range_succ,sum_range_zero,zero_add,
    iteratedDeriv_zero,iteratedDeriv_one,first_log,second_log N N0,sub_zero,smul_eq_mul]
  norm_num
  ring

theorem actual_taylor(N0:2≤N):
    Tendsto (fun t:ℝ ↦(log (AdjointWilsonMeasure.wilson N t)-(N:ℝ)*t^2)/t^2) (𝓝 0) (𝓝 0):=by
  have H:=Real.taylor_tendsto (x₀:=(0:ℝ)) (s:=univ) (convex_univ) (mem_univ _) (smooth N).contDiffOn
  rw [nhdsWithin_univ] at H
  simp_rw [taylor_polynomial N N0,sub_zero] at H
  apply H.congr'
  filter_upwards with t
  rw [log_charged N N0]
  ring

def coupon(lam:ℝ):ℝ:=sqrt lam/(2*sqrt N)
def physical(lam:ℝ):ℝ:=log (AdjointWilsonMeasure.wilson N (coupon N lam))
theorem physical_weak(N0:2≤N):
    Tendsto (fun lam:ℝ ↦physical N lam/lam) (𝓝[>] (0:ℝ)) (𝓝 (1/4)):=by
  have P:0<(N:ℝ):=by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have C:Continuous (coupon N):=by unfold coupon;fun_prop
  have U:=C.continuousAt (x:=(0:ℝ))
  have E:coupon N 0=0:=by simp [coupon]
  rw [ContinuousAt,E] at U
  have U1:Tendsto (coupon N) (𝓝[>] (0:ℝ)) (𝓝 0):=U.mono_left nhdsWithin_le_nhds
  have T:=((((actual_taylor N N0).comp U1).div_const (4*(N:ℝ))).add
    (tendsto_const_nhds (x:=(1/4:ℝ))))
  rw [zero_div,zero_add] at T
  apply T.congr'
  filter_upwards [self_mem_nhdsWithin] with lam L
  have L0:0<lam:=L.out
  have Q:coupon N lam^2=lam/(4*N):=by
    unfold coupon
    rw [div_pow,mul_pow,sq_sqrt P.le,sq_sqrt L0.le]
    norm_num
  unfold physical
  change (log (AdjointWilsonMeasure.wilson N (coupon N lam))-(N:ℝ)*(coupon N lam)^2)/(coupon N lam)^2/(4*N)+1/4=_
  rw [Q]
  field_simp [P.ne',L0.ne'] <;>ring

#print axioms second_log
#print axioms physical_weak
end AdS5CFT4.Localization.AdjointWilsonWeak
