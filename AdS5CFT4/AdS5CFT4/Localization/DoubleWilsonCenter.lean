import AdS5CFT4.Localization.DoubleWilson
import AdS5CFT4.Localization.Center
/-! # Exact center separation of the measured connected Wilson cylinder
The SU(N) traces use the actual projected eigenvalues. The common U(1)
Gaussian generates a correlation at order N^0 for the unnormalized
traces in 't Hooft scaling, so subtracting it must precede the limit. -/
open Real Finset MeasureTheory
noncomputable section
namespace AdS5CFT4.Localization.DoubleWilsonCenter
open WilsonExchange

def doubleSU (N:ℕ)(s t:ℝ):ℝ:=
  (∫x:cartan N,weylWeight x*(∑i,exp (s*traceFree x i))*(∑i,exp (t*traceFree x i)) ∂gaussianCartan N)/partition N

def connectedSU (N:ℕ)(s t:ℝ):ℝ:=
  doubleSU N s t-((N:ℝ)*wilsonSU N s)*((N:ℝ)*wilsonSU N t)

theorem centered_mark{N:ℕ}(j k:Fin N)(s t:ℝ)(x:cartan N):
    sourceWeight (fun i↦mark j k s t i-(s+t)/N) x=
      weylWeight x*exp (s*traceFree x j)*exp (t*traceFree x k):=by
  unfold sourceWeight
  rw [←exp_sum,mul_assoc,←exp_add]
  congr 2
  have S (i:Fin N)(u:ℝ):(∑l,singleSource i u l*x l)=u*x i:=by
    rw [sum_eq_single i]
    · simp [singleSource]
    · intro l _ hl;simp [singleSource,hl]
    · simp
  simp_rw [sub_mul,sum_sub_distrib,mark,Pi.add_apply,add_mul,sum_add_distrib,S,←Finset.mul_sum,traceFree]
  ring

theorem actual_marks(N:ℕ)(s t:ℝ):doubleSU N s t=
    (∑j:Fin N,∑k,sourceIntegral (fun i↦mark j k s t i-(s+t)/N))/partition N:=by
  unfold doubleSU
  have E(x:cartan N):weylWeight x*(∑j,exp (s*traceFree x j))*(∑k,exp (t*traceFree x k))=
      ∑j:Fin N,∑k,sourceWeight (fun i↦mark j k s t i-(s+t)/N) x:=by
    simp only [centered_mark,Finset.mul_sum,Finset.sum_mul]
    exact Finset.sum_comm
  simp_rw [E]
  rw [integral_finsetSum _ (fun j _↦integrable_finsetSum _ (fun k _↦integrable_sourceWeight _))]
  simp only [integral_finsetSum _ (fun k _ ↦integrable_sourceWeight _),sourceIntegral]

theorem mark_center_factor{N:ℕ}(H:0<N)(j k:Fin N)(s t:ℝ):
    sourceIntegral (fun i↦mark j k s t i-(s+t)/N)=
      exp (-(s+t)^2/(2*N))*sourceIntegral (mark j k s t):=by
  have F:(N:ℝ)≠0:=by exact_mod_cast H.ne'
  have J:∑i,mark j k s t i=s+t:=by simp [mark,Pi.add_apply,sum_add_distrib,singleSource]
  simp_rw [sub_eq_add_neg]
  rw [sourceIntegral_common_shift,J]
  congr 2
  field_simp <;> ring

theorem double_center_factor{N:ℕ}(H:0<N)(s t:ℝ):
    doubleSU N s t=exp (-(s+t)^2/(2*N))*DoubleWilson.doubleTrace N s t:=by
  rw [actual_marks,DoubleWilson.measured_sum]
  simp_rw [mark_center_factor H,←Finset.mul_sum]
  ring

theorem covariance_center_factor{N:ℕ}(H:0<N)(s t:ℝ):
    connectedSU N s t=exp (-(s+t)^2/(2*N))*DoubleWilson.connected N s t+
      (exp (-(s+t)^2/(2*N))-exp (-(s^2+t^2)/(2*N)))*((N:ℝ)*wilson N s)*((N:ℝ)*wilson N t):=by
  unfold connectedSU DoubleWilson.connected
  rw [double_center_factor H,wilsonSU_factor N H,wilsonSU_factor N H]
  have E:exp (-s^2/(2*N))*exp (-t^2/(2*N))=exp (-(s^2+t^2)/(2*N)):=by
    rw [←exp_add];congr 1;ring
  rw [←E]
  ring
#print axioms actual_marks
#print axioms double_center_factor
#print axioms covariance_center_factor
end AdS5CFT4.Localization.DoubleWilsonCenter
