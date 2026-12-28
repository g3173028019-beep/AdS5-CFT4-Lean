import AdS5CFT4.Localization.SymmetricMeasuredResponse
import AdS5CFT4.Localization.SymmetricOccupationQuadratic
import AdS5CFT4.Localization.SymmetricSUNCasimir
import AdS5CFT4.Localization.MassPairs
/-! # Actual measured finite-N Symᵏ SU(N) zero-source cumulants
The positive multiset pushforward is precisely the measured
symmetric representation. Its first moment is zero after centering;
its true second moment uses the finite Bose occupation contraction
and the independently measured Gaussian traceless radius N²−1.
Thus the physical λ coefficient extracted from the κ² cumulant
agrees with the separate actual polynomial SU(N) Casimir.
-/
open Real MeasureTheory ProbabilityTheory Finset Set
noncomputable section
namespace AdS5CFT4.Localization.SymmetricSUNWeak
open SymmetricCharacter SymmetricOccupationQuadratic
open SymmetricMeasuredResponse MassLinear MassPairs

def radiusSq {N:ℕ}(x:cartan N):ℝ:=∑i,(traceFree x i)^2
theorem radius_identity {N:ℕ}(N0:0<N)(x:cartan N):
    radiusSq x=(∑i,(x i)^2)-(traceX x)^2/N:=by
  have P:(N:ℝ)≠0:=by positivity
  have H(i:Fin N):(x i-traceX x/N)^2=(x i)^2+(-2*traceX x/N)*x i+(traceX x/N)^2:=by ring
  change (∑i,(x i-traceX x/N)^2)=_
  simp only [H,sum_add_distrib,←mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  change (∑i,(x i)^2)+(-2*traceX x/N)*traceX x+_ =_
  field_simp [P] <;>ring

theorem radius_integral {N:ℕ}(N0:0<N):
    (∫x:cartan N,radiusSq x ∂weylMeasure N)=((N:ℝ)^2-1)*partition N:=by
  have I:Integrable (fun x:cartan N ↦∑i,(x i)^2) (weylMeasure N):=
    integrable_finsetSum univ (fun i _ ↦int_coord i 2)
  have J:Integrable (fun x:cartan N ↦(traceX x)^2) (weylMeasure N):=by
    rw [trace_lin]
    exact power _ _
  simp_rw [radius_identity N0]
  rw [integral_sub I (J.div_const _),integral_div,coordinate_sq N0,trace_sq]
  field_simp [show (N:ℝ)≠0 by positivity] <;>ring

theorem source_actual {N k:ℕ}(p:Sym (Fin N) k)(x:cartan N):
    lin (sourceVec p) x=sourceScale N k*amplitude p (traceFree x):=by
  have E(i:Fin N):sourceVec p i*x i=sourceScale N k*((p.val.count i:ℝ)*x i)-
      ((k:ℝ)*sourceScale N k/N)*x i:=by unfold sourceVec centeredCoeff occupation;ring
  have S:lin (sourceVec p) x=sourceScale N k*(∑i:Fin N,(p.val.count i:ℝ)*x i)-
      ((k:ℝ)*sourceScale N k/N)*(∑i,x i):=by
    unfold lin
    simp_rw [E,sum_sub_distrib,←mul_sum]
  have T:amplitude p (traceFree x)=(∑i:Fin N,(p.val.count i:ℝ)*x i)-
      (k:ℝ)*((∑i,x i)/N):=by
    unfold amplitude traceFree
    simp_rw [mul_sub,sum_sub_distrib,←sum_mul,←Nat.cast_sum,counts]
  rw [S,T]
  ring

def moment(N k d:ℕ):ℝ:=∫y:ℝ,y^d ∂characterMeasure N k

theorem marked_pow_i {N k:ℕ}(p:Sym (Fin N) k)(d:ℕ):
    Integrable (fun y:ℝ ↦y^d) (markedMeasure p):=by
  unfold markedMeasure
  rw [integrable_map_measure (by apply Continuous.aestronglyMeasurable;fun_prop) (source_meas p).aemeasurable]
  exact power _ d

theorem marked_pow {N k:ℕ}(p:Sym (Fin N) k)(d:ℕ):
    (∫y:ℝ,y^d ∂markedMeasure p)=∫x,(lin (sourceVec p) x)^d ∂weylMeasure N:=by
  rw [markedMeasure,integral_map (source_meas p).aemeasurable (by apply Continuous.aestronglyMeasurable;fun_prop)]

theorem moment_eq (N k d:ℕ):
    moment N k d=∫x:cartan N,∑p:Sym (Fin N) k,(lin (sourceVec p) x)^d ∂weylMeasure N:=by
  unfold moment characterMeasure
  rw [integral_finsetSum_measure (fun p _ ↦marked_pow_i p d)]
  simp_rw [marked_pow]
  rw [integral_finsetSum _ (fun p _ ↦power (sourceVec p) d)]

theorem first_moment {N k:ℕ}(N0:0<N)(K:2≤k):moment N k 1=0:=by
  rw [moment_eq]
  simp_rw [pow_one,source_actual,←Finset.mul_sum,first_amplitude K,traceFree_sum N0,mul_zero,integral_zero]

theorem second_moment {N k:ℕ}(N0:0<N)(K:2≤k):
    moment N k 2=(sourceScale N k)^2*(A N k+B N k)*(((N:ℝ)^2-1)*partition N):=by
  rw [moment_eq]
  simp_rw [source_actual,mul_pow,←Finset.mul_sum,tracefree_quadratic K _ (traceFree_sum N0 _)]
  change (∫x:cartan N,(sourceScale N k)^2*((A N k+B N k)*radiusSq x) ∂weylMeasure N)=_
  rw [integral_const_mul,integral_const_mul,radius_integral N0]
  ring

def logMGF(N k:ℕ)(b:ℝ):ℝ:=cgf (fun y:ℝ ↦y) (characterMeasure N k) b

theorem mgf_zero (N k:ℕ):
    mgf (fun y:ℝ ↦y) (characterMeasure N k) 0=partition N*(dim N k:ℝ):=by
  unfold mgf characterMeasure
  rw [integral_finsetSum_measure (fun p _ ↦marked_exp_i p 0)]
  simp only [zero_mul,exp_zero]
  have H(p:Sym (Fin N) k):(∫_:ℝ,(1:ℝ) ∂markedMeasure p)=partition N:=by
    rw [markedMeasure,integral_map (source_meas p).aemeasurable (by fun_prop)]
    exact measure_one N
  simp_rw [H,sum_const,card_univ,nsmul_eq_mul]
  unfold dim
  ring

theorem log_first {N k:ℕ}(N0:0<N)(K:2≤k):deriv (logMGF N k) 0=0:=by
  unfold logMGF
  have H:(0:ℝ)∈interior (integrableExpSet (fun y:ℝ ↦y) (characterMeasure N k)):=by rw [exp_all];simp
  rw [deriv_cgf_zero H]
  have E:(∫y:ℝ,y ∂characterMeasure N k)=moment N k 1:=by simp [moment]
  rw [E,first_moment N0 K,zero_div]

theorem log_second {N k:ℕ}(N0:0<N)(K:2≤k):
    iteratedDeriv 2 (logMGF N k) 0=(sourceScale N k)^2*
      ((k:ℝ)*((N:ℝ)+k)/(N*(N+1)))*((N:ℝ)^2-1):=by
  have P:0<(N:ℝ):=by positivity
  have Z:0<(dim N k:ℝ):=by exact_mod_cast dim_pos N0 k
  unfold logMGF
  have H:(0:ℝ)∈interior (integrableExpSet (fun y:ℝ ↦y) (characterMeasure N k)):=by rw [exp_all];simp
  rw [iteratedDeriv_two_cgf H,show deriv (cgf (fun y:ℝ ↦y) (characterMeasure N k)) 0=0 from log_first N0 K]
  simp only [zero_mul,exp_zero,mul_one,zero_pow (by decide : 2≠0),sub_zero]
  change moment N k 2 /mgf (fun y:ℝ ↦y) (characterMeasure N k) 0=_
  rw [second_moment N0 K,mgf_zero]
  calc
    _=(sourceScale N k)^2*((A N k+B N k)/(dim N k:ℝ))*((N:ℝ)^2-1):=by
      field_simp [Z.ne',(partition_pos N).ne'] <;>ring
    _=_:=by rw [normalized_coefficient N0 K]

def weakCoefficient(N k:ℕ):ℝ:=
  ((k:ℝ)/(4*N))^2*iteratedDeriv 2 (logMGF N k) 0/2

theorem weak_casimir {N k:ℕ}(N0:0<N)(K:2≤k):
    weakCoefficient N k=SymmetricSUNCasimir.value N k/(4*N):=by
  have P:0<(N:ℝ):=by positivity
  have K0:0<(k:ℝ):=by exact_mod_cast (show 0<k by omega)
  unfold weakCoefficient
  rw [log_second N0 K]
  unfold sourceScale SymmetricSUNCasimir.value
  simp only [div_pow,mul_pow,sq_sqrt P.le]
  field_simp [P.ne',K0.ne',show (N:ℝ)+1≠0 by positivity] <;>ring

#print axioms radius_integral
#print axioms first_moment
#print axioms second_moment
#print axioms log_second
#print axioms weak_casimir
end AdS5CFT4.Localization.SymmetricSUNWeak
