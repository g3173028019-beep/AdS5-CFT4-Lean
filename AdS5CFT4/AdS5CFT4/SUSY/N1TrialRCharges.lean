import AdS5CFT4.SUSY.SingletonScalarCartan
import AdS5CFT4.Gauge.AnomalyLedger
/-! Actual N=1 embedding of the N=4 SU(4) Cartan. The
distinguished Weyl gaugino has charge 1, three adjoint
chiral fermions have charges r_i−1 with r1+r2+r3=2.
Read the scalar weights on the genuine fermionic exterior
singleton, not assigned labels independent of SU4. -/
noncomputable section
namespace AdS5CFT4.SUSY.Singleton.N1Trial
open Finset BigOperators
def charge(x y:ℝ)(i:Fin 4):ℝ:=![1,x-1,y-1,1-x-y] i
lemma charge_sum(x y:ℝ):∑i:Fin 4,charge x y i=0:=by
 simp [charge,Fin.sum_univ_four];ring
def trialR(x y:ℝ):Op:=∑a:Fin 4,(charge x y a:ℂ) • R a a
theorem actual_R_read(x y:ℝ)(m:BI→₀ℕ)(s:Finset (Fin 4)):
 trialR x y (basis (m,s))=(∑a∈s,(charge x y a:ℂ)) • basis (m,s):=by
 unfold trialR
 simp only [LinearMap.sum_apply,LinearMap.smul_apply,Rdiag_read,smul_smul,←Finset.sum_smul,rEig]
 congr 1
 simp_rw [mul_sub,Finset.sum_sub_distrib]
 have E:∑a:Fin 4,(charge x y a:ℂ)*((s.card:ℂ)/4)=0:=by
  rw [←Finset.sum_mul,←Complex.ofReal_sum,charge_sum,Complex.ofReal_zero,zero_mul]
 rw [E,sub_zero]
 simp_rw [mul_ite,mul_one,mul_zero]
 rw [←Finset.sum_filter]
 simp
theorem actual_fermion_weight(x y:ℝ)(m:BI→₀ℕ)(a:Fin 4):
 trialR x y (basis (m,{a}))=(charge x y a:ℂ) • basis (m,{a}):=by rw [actual_R_read,Finset.sum_singleton]
theorem actual_scalar_weight(x y:ℝ)(a:Fin 4)(h:a≠0):
 trialR x y (basis ((0:BI→₀ℕ),{0,a}))=(1+(charge x y a:ℂ)) • basis ((0:BI→₀ℕ),{0,a}):=by
 rw [actual_R_read,Finset.sum_insert (by simpa using h.symm),Finset.sum_singleton]
 rfl
lemma three_scalar_charges(x y:ℝ):(1+charge x y 1)+(1+charge x y 2)+(1+charge x y 3)=2:=by simp [charge];ring
/-- Same actual adjoint colour space rank as Gauge.Anomaly.
The new trial matrix uses variable charges, distinct from the
previous fixed 2/3 anomaly functional. -/
def trialMatrix(d:ℕ)(x y:ℝ):Matrix (Fin d×Fin 4) (Fin d×Fin 4) ℝ:=
 Matrix.diagonal (fun p=>charge x y p.2)
def trialA(d:ℕ)(x y:ℝ):ℝ:=(9*((trialMatrix d x y)^3).trace-3*(trialMatrix d x y).trace)/32
theorem actual_trial_traces(d:ℕ)(x y:ℝ):
 (trialMatrix d x y).trace=0∧((trialMatrix d x y)^3).trace=3*(d:ℝ)*x*y*(2-x-y):=by
 constructor <;>simp [trialMatrix,Matrix.diagonal_pow,Matrix.trace_diagonal,Fintype.sum_prod_type,Fin.sum_univ_four,charge] <;>ring
theorem actual_trial_poly(d:ℕ)(x y:ℝ):trialA d x y=(27/32:ℝ)*(d:ℝ)*x*y*(2-x-y):=by
 rw [trialA,(actual_trial_traces d x y).1,(actual_trial_traces d x y).2]
 ring
#print axioms actual_R_read
#print axioms actual_scalar_weight
#print axioms actual_trial_traces
#print axioms actual_trial_poly
end AdS5CFT4.SUSY.Singleton.N1Trial
