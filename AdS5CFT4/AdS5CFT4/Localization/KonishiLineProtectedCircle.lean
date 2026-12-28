import AdS5CFT4.Localization.KonishiLineSource
import AdS5CFT4.Localization.DefectResponse
/-! Independent protected normalization test of the same free bulk
scalar contractions: null complex polarization (Φ6+iΦ5), actual unit
circle center with its arc-length scalar coupling, then compare the
weak coefficient with the measured S⁴ circular-Weyl response.
The selected chiral/response identification is the protected Ward
input of the already established localization dictionary. -/
noncomputable section
open Real Complex Filter MeasureTheory Finset
open scoped Topology ComplexConjugate
namespace AdS5CFT4.Localization.KonishiLine

def nullPol(i:Fin 6):ℂ:=if i=5 then 1 else if i=4 then I else 0
theorem null_sq:∑i:Fin 6,(nullPol i)^2=0:=by norm_num [nullPol,Fin.sum_univ_succ,Complex.I_sq]
theorem null_norm:∑i:Fin 6,nullPol i*conj (nullPol i)=2:=by norm_num [nullPol,Fin.sum_univ_succ,Complex.I_mul_I]
theorem null_proj:nullPol 5=1:=by norm_num [nullPol]

theorem circle_order{r:ℝ}(R:0<r):
    (∫t:ℝ in 0..2*π,(1/r)*(∫u:ℝ in 0..t,1/r))=2*π^2/r^2:=by
  simp_rw [intervalIntegral.integral_const]
  simp only [sub_zero,smul_eq_mul]
  have E(t:ℝ):(1/r)*(t*(1/r))=1/r^2*t:=by ring
  simp_rw [E]
  rw [intervalIntegral.integral_const_mul,integral_id]
  ring

def bornCircle(N:ℕ)(κ r:ℝ):ℝ:=
  κ^2*lineTraceColor N*(∫t:ℝ in 0..2*π,1/r*(∫u:ℝ in 0..t,1/r))/(κ*Real.sqrt (2*d N))
theorem born_circle_exact{N:ℕ}(H:1<N){κ r:ℝ}(K:0<κ)(R:0<r):
    bornCircle N κ r=κ*d N*π^2/((N:ℝ)*Real.sqrt (2*d N)*r^2):=by
  unfold bornCircle
  rw [lineTraceColor,local_su (by omega),circle_order R]
  have P:=rank_pos H
  have S:0<Real.sqrt (2*d N):=sqrt_pos.mpr (by positivity)
  field_simp [K.ne',R.ne',S.ne',show (N:ℝ)≠0 by positivity] <;> ring

def physicalWeakSlope(N:ℕ):ℝ:=d N/(4*(N:ℝ)^2*Real.sqrt (2*d N))
theorem born_weak_coefficient{N:ℕ}(H:1<N){lam:ℝ}(L:0<lam):
    bornCircle N (lam/(4*π^2*N)) 1/lam=physicalWeakSlope N:=by
  rw [born_circle_exact H (by positivity) (by norm_num)]
  unfold physicalWeakSlope
  have P:=rank_pos H
  have S:0<Real.sqrt (2*d N):=sqrt_pos.mpr (by positivity)
  field_simp [L.ne',S.ne',pi_ne_zero,show (N:ℝ)≠0 by positivity]
theorem compare_circle_response{N:ℕ}(H:1<N):
    Tendsto (fun lam:ℝ↦(4*π^2/Real.sqrt (2*d N))*circleResponse (circleSU N) lam/lam)
      (𝓝[>]0) (𝓝 (physicalWeakSlope N)):=by
  have K:= (weak_responseSU (N:=N) (by omega)).const_mul (4*π^2/Real.sqrt (2*d N))
  have P:=rank_pos H
  have S:0<Real.sqrt (2*d N):=sqrt_pos.mpr (by positivity)
  have E:4*π^2/Real.sqrt (2*d N)*((1-1/(N:ℝ)^2)/(16*π^2))=physicalWeakSlope N:=by
    unfold physicalWeakSlope d
    field_simp [S.ne',pi_ne_zero,show (N:ℝ)≠0 by positivity]
    ring
  rw [E] at K
  apply K.congr'
  filter_upwards with lam
  ring
#print axioms circle_order
#print axioms born_weak_coefficient
#print axioms compare_circle_response
end AdS5CFT4.Localization.KonishiLine
