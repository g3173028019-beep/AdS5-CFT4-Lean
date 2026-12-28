import AdS5CFT4.Gauge.NullAxionMetric
/-! Actual spacelike-circle reduction of the sourced AdS5 wave,
not a formal lower-dimensional Lifshitz metric fit. Write circle
radius S>0, Q=S², with physical 4d Einstein metric convention
ds5²=S⁻¹ds4²+S²(du+A)² (Chemissany–Hartong Eq27). -/
noncomputable section
namespace AdS5CFT4.Gauge.NullAxion
open Real Matrix
abbrev J:=Fin 4
def physicalIndex:J→I:=![0,2,3,4]
def pot(L S z:ℝ):ℝ:= -L^2/(S^2*z^2)
def g4 (L S z:ℝ)(i j:J):ℝ:=if i=j then
    (if i=1 then -L^4/(S*z^4) else S*L^2/z^2) else 0
def inv4 (L S z:ℝ)(i j:J):ℝ:=if i=j then
    (if i=1 then -S*z^4/L^4 else z^2/(S*L^2)) else 0
def square4(L S z:ℝ)(u:J→ℝ):ℝ:=∑i:J,∑j:J,u i*g4 L S z i j*u j
def covSquare4(L S z:ℝ)(p:J→ℝ):ℝ:=∑i:J,∑j:J,p i*inv4 L S z i j*p j
def horiz(L S z:ℝ)(p:I→ℝ)(i:J):ℝ:=
    p (physicalIndex i)-(if i=1 then pot L S z*p 1 else 0)
theorem actual_Einstein_frame_vector {L S z:ℝ}(hl:0<L)(hs:0<S)(hz:0<z)(u:I→ℝ):
    (∑i:I,∑j:I,u i*metric L (S^2) z i j*u j)=
      square4 L S z (fun i=>u (physicalIndex i))/S+S^2*(u 1+pot L S z*u 2)^2:=by
  unfold square4
  norm_num [metric,g4,eta,delta,physicalIndex,pot,Fin.sum_univ_succ]
  field_simp [hl.ne',hs.ne',hz.ne'] <;>ring
theorem actual_Einstein_frame_covector {L S z:ℝ}(hl:0<L)(hs:0<S)(hz:0<z)(p:I→ℝ):
    (∑i:I,∑j:I,p i*inverse L (S^2) z i j*p j)=
      S*covSquare4 L S z (horiz L S z p)+p 1^2/S^2:=by
  unfold covSquare4 horiz
  norm_num [inverse,inv4,eta,delta,physicalIndex,pot,Fin.sum_univ_succ]
  field_simp [hl.ne',hs.ne',hz.ne'] <;>ring
theorem actual_inverse4 {L S z:ℝ}(hl:0<L)(hs:0<S)(hz:0<z)(i j:J):
    (∑k:J,g4 L S z i k*inv4 L S z k j)=if i=j then 1 else 0:=by
  fin_cases i <;>fin_cases j <;>norm_num [g4,inv4,Fin.sum_univ_succ] <;>
    field_simp [hl.ne',hs.ne',hz.ne'] <;>ring

def liftScale(t:ℝ)(u:J→ℝ)(i:J):ℝ:=if i=1 then t^2*u i else t*u i
theorem actual_z2_scaling {L S z t:ℝ}(hl:0<L)(hs:0<S)(hz:0<z)(ht:0<t)(u:J→ℝ):
    square4 L S (t*z) (liftScale t u)=square4 L S z u ∧
      pot L S (t*z)*(liftScale t u 1)=pot L S z*u 1:=by
  unfold square4 pot liftScale
  norm_num [g4,Fin.sum_univ_succ]
  constructor <;>field_simp [hl.ne',hs.ne',hz.ne',ht.ne'] <;>ring

def lowerVolume(L S z:ℝ):ℝ:=sqrt (abs (Matrix.det (fun i j=>g4 L S z i j:Matrix J J ℝ)))
theorem actual_lower_volume {L S z:ℝ}(hl:0<L)(hs:0<S)(hz:0<z):
    lowerVolume L S z=S*L^5/z^5:=by
  have E:(fun i j=>g4 L S z i j:Matrix J J ℝ)=diagonal (fun i=>if i=1 then -L^4/(S*z^4) else S*L^2/z^2):=by
    ext i j;by_cases h:i=j <;>simp [g4,h]
  have D:Matrix.det (fun i j=>g4 L S z i j:Matrix J J ℝ)= -(S*L^5/z^5)^2:=by
    rw [E,det_diagonal]
    norm_num [Fin.prod_univ_succ]
    field_simp [hs.ne',hz.ne'] <;>ring
  unfold lowerVolume
  rw [D,abs_neg,abs_of_nonneg (sq_nonneg _),sqrt_sq (by positivity)]
#print axioms actual_Einstein_frame_vector
#print axioms actual_Einstein_frame_covector
#print axioms actual_z2_scaling
#print axioms actual_lower_volume
end AdS5CFT4.Gauge.NullAxion
