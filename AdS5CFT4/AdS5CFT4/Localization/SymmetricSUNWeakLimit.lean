import AdS5CFT4.Localization.SymmetricSUNWeak
import Mathlib.Analysis.Calculus.Taylor
/-! # Physical λ→0⁺ slope of the actual symmetric SU(N) circle
The independently measured zero-source cumulants enter the genuine
second Taylor remainder estimate of the true log-MGF. Composing
with κ=k√λ/(4N) is continuous; on λ>0 its square is exactly
(k/(4N))² λ. Consequently the complete real log-character  right
difference quotient converges to C₂/(4N), including the original
Gaussian weight, normalization and centre subtraction. No formal
power series or derivative interchange with a rank limit.
-/
open Real Filter Set ProbabilityTheory Finset
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.SymmetricSUNWeakLimit
open SymmetricCharacter SymmetricMeasuredResponse SymmetricSUNWeak

def c(N k:ℕ):ℝ:=(k:ℝ)/(4*N)
def charge(N k:ℕ)(lam:ℝ):ℝ:=c N k*sqrt lam
def physicalLog(N k:ℕ)(lam:ℝ):ℝ:=log (wilsonSym N k (sqrt lam/(2*sqrt N)))

theorem charge_source {N k:ℕ}(N0:0<N)(K:2≤k)(lam:ℝ):
    charge N k lam*sourceScale N k=sqrt lam/(2*sqrt N):=by
  have P:0<(N:ℝ):=by positivity
  unfold charge c sourceScale
  field_simp [P.ne',show (k:ℝ)≠0 by positivity,(sqrt_pos.2 P).ne']
  rw [sq_sqrt P.le]
  ring

theorem physical_exact {N k:ℕ}(N0:0<N)(K:2≤k)(lam:ℝ):
    physicalLog N k lam=logMGF N k (charge N k lam)-logMGF N k 0:=by
  unfold logMGF cgf
  have D:0<(dim N k:ℝ):=by exact_mod_cast dim_pos N0 k
  rw [mgf_zero,measured_mgf,log_mul (wilson_pos N0 _).ne' (mul_pos (partition_pos N) D).ne',
    charge_source N0 K]
  unfold physicalLog
  ring

theorem physical_zero {N k:ℕ}(N0:0<N)(K:2≤k):physicalLog N k 0=0:=by
  rw [physical_exact N0 K]
  simp [charge]

theorem taylor_polynomial {N k:ℕ}(N0:0<N)(K:2≤k)(b:ℝ):
    taylorWithinEval (logMGF N k) 2 univ 0 b=
      logMGF N k 0+iteratedDeriv 2 (logMGF N k) 0*b^2/2:=by
  rw [taylor_within_apply]
  simp only [iteratedDerivWithin_univ,sum_range_succ,Finset.sum_range_zero,zero_add,
    iteratedDeriv_zero,iteratedDeriv_one,log_first N0 K,sub_zero,smul_eq_mul]
  norm_num
  ring

theorem actual_taylor {N k:ℕ}(N0:0<N)(K:2≤k):
    Tendsto (fun x:ℝ ↦(logMGF N k x-logMGF N k 0-
      iteratedDeriv 2 (logMGF N k) 0*x^2/2)/x^2) (𝓝 0) (𝓝 0):=by
  have D:ContDiff ℝ 2 (logMGF N k):=cgf_smooth N k
  have H:=Real.taylor_tendsto (x₀:=(0:ℝ)) (s:=univ) (convex_univ) (mem_univ _) D.contDiffOn
  rw [nhdsWithin_univ] at H
  simp_rw [taylor_polynomial N0 K,sub_zero] at H
  apply H.congr'
  filter_upwards with x
  ring

theorem charge_zero_tendsto(N k:ℕ):
    Tendsto (charge N k) (𝓝[>] (0:ℝ)) (𝓝 0):=by
  have H:Continuous (charge N k):=by unfold charge;fun_prop
  have T:=H.continuousAt (x:=(0:ℝ))
  have E:charge N k 0=0:=by simp [charge]
  rw [ContinuousAt,E] at T
  exact T.mono_left nhdsWithin_le_nhds

theorem physical_slope {N k:ℕ}(N0:0<N)(K:2≤k):
    Tendsto (fun lam:ℝ ↦(physicalLog N k lam-physicalLog N k 0)/lam)
      (𝓝[>] (0:ℝ)) (𝓝 (SymmetricSUNCasimir.value N k/(4*N))):=by
  have H:=((actual_taylor N0 K).comp (charge_zero_tendsto N k)).const_mul ((c N k)^2)
  have T:=H.add (tendsto_const_nhds (x:=weakCoefficient N k))
  rw [mul_zero,zero_add,weak_casimir N0 K] at T
  apply T.congr'
  filter_upwards [self_mem_nhdsWithin] with lam L
  have L0:0<lam:=L.out
  let q:=charge N k lam
  have Q:0<q:=by unfold q charge c;positivity
  have E:q^2=(c N k)^2*lam:=by unfold q charge;rw [mul_pow,sq_sqrt L0.le]
  rw [←weak_casimir N0 K]
  change (c N k)^2*((logMGF N k q-logMGF N k 0-
    iteratedDeriv 2 (logMGF N k) 0*q^2/2)/q^2)+weakCoefficient N k=_
  rw [physical_exact N0 K,physical_zero N0 K,sub_zero]
  have F:weakCoefficient N k=(c N k)^2*iteratedDeriv 2 (logMGF N k) 0/2:=rfl
  rw [F,E]
  have C:c N k≠0:=by unfold c;positivity
  change _=(logMGF N k q-logMGF N k 0)/lam
  field_simp [C,L0.ne'] <;>ring

#print axioms actual_taylor
#print axioms physical_slope
end AdS5CFT4.Localization.SymmetricSUNWeakLimit
