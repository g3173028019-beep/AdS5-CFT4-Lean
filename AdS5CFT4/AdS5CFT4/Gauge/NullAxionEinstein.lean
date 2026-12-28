import AdS5CFT4.Gauge.NullAxionConnectionJet
import AdS5CFT4.Gauge.NullAxionQuadratic
/-! Original five-dimensional Ricci tensor and actual null-axion
source. The chosen F5-only S5 truncation with constant dilaton
has the known 5d Einstein/axion-dilaton action input. This
independently establishes the metric coefficient from EOM. -/
noncomputable section
namespace AdS5CFT4.Gauge.NullAxion
open Matrix Real Filter Set
open scoped Topology
def Ric(L Q z:ℝ)(a b:I):ℝ:=
    (∑k:I,coordD (fun r=>Γ L Q r k a b) z k)-coordD (fun r=>traceΓ L Q r a) z b+
      ∑k:I,∑j:I,(Γ L Q z k k j*Γ L Q z j a b-Γ L Q z k b j*Γ L Q z j a k)
theorem eta_symm(a b:I):eta a b=eta b a:=by
  fin_cases a <;>fin_cases b <;>norm_num [eta]
theorem conn_symm {L Q z:ℝ}(hl:0<L)(hz:0<z)(k a b:I):
    Γ L Q z k a b=Γ L Q z k b a:=by
  rw [actual_connection hl hz,actual_connection hl hz]
  unfold coeff
  rw [eta_symm a b]
  ring
theorem actual_trace_product {L Q z:ℝ}(hl:0<L)(hz:0<z)(a b:I):
    (∑k:I,∑j:I,Γ L Q z k k j*Γ L Q z j a b)=
      ∑j:I,traceΓ L Q z j*Γ L Q z j a b:=by
  calc
    _=∑k:I,∑j:I,Γ L Q z k j k*Γ L Q z j a b:=by
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro j _
      rw [conn_symm hl hz k k j]
    _= _:=by
      rw [Finset.sum_comm]
      simp_rw [←Finset.sum_mul]
      rfl
theorem ricci_sum_split {L Q z:ℝ}(hl:0<L)(hz:0<z)(a b:I):
    Ric L Q z a b=coeffD L Q z 0 a b-delta b 0*(5/z^2*delta a 0)+
      (-5/z)*coeff L Q z 0 a b-
      ((7*delta a 0*delta b 0-2*eta a b)/z^2+2*Q/L^2*delta a 1*delta b 1):=by
  unfold Ric
  simp_rw [actual_conn_partial hl hz,trace_partial hl hz,Finset.sum_sub_distrib]
  rw [actual_trace_product hl hz]
  simp_rw [actual_trace hl hz,actual_connection hl hz]
  rw [actual_quadratic hl hz]
  have D:(∑k:I,delta k 0*coeffD L Q z k a b)=coeffD L Q z 0 a b:=by
    simp [delta,Finset.sum_ite_eq']
  have T:(∑j:I,-5/z*delta j 0*coeff L Q z j a b)=(-5/z)*coeff L Q z 0 a b:=by
    simp_rw [mul_assoc,←Finset.mul_sum]
    simp [delta,Finset.sum_ite_eq']
  rw [D,T]
  ring
theorem zero_slot_symm(i:I):delta 0 i=delta i 0:=by
  by_cases E:i=0 <;>simp [delta,E,Ne.symm]
theorem zero_conn(L Q z:ℝ)(a b:I):
    coeff L Q z 0 a b= -(2*delta a 0*delta b 0-eta a b)/z ∧
    coeffD L Q z 0 a b=(2*delta a 0*delta b 0-eta a b)/z^2:=by
  unfold coeff coeffD
  rw [zero_slot_symm b,zero_slot_symm a]
  norm_num [show delta (0:I) 0=1 by rfl,show delta (0:I) 2=0 by rfl]
  constructor <;>ring
theorem actual_Ricci {L Q z:ℝ}(hl:0<L)(hz:0<z)(a b:I):
    Ric L Q z a b+4/L^2*metric L Q z a b=2*Q/L^2*delta a 1*delta b 1:=by
  rw [ricci_sum_split hl hz,(zero_conn L Q z a b).1,(zero_conn L Q z a b).2]
  unfold metric
  field_simp [hl.ne',hz.ne'] <;>ring

def sourceQ(L k φ:ℝ):ℝ:=L^2*exp (2*φ)*k^2/4
theorem sourceQ_pos {L k φ:ℝ}(hl:0<L)(hk:k≠0):0<sourceQ L k φ:=by unfold sourceQ;positivity
def axion(k:ℝ)(p:I→ℝ):ℝ:=k*p 1
def replace(p:I→ℝ)(i:I)(x:ℝ)(j:I):ℝ:=if i=j then x else p j
theorem actual_axion_jet(k:ℝ)(p:I→ℝ)(i:I):
    HasDerivAt (fun t=>axion k (replace p i t)) (k*delta i 1) (p i):=by
  by_cases E:i=1
  · subst i;simpa [axion,replace,delta] using (hasDerivAt_id' (p 1)).const_mul k
  · simp [axion,replace,delta,E];exact hasDerivAt_const _ _
def raisedAx(L Q z k:ℝ)(i:I):ℝ:=∑j:I,inverse L Q z i j*(k*delta j 1)
theorem actual_raised_axion(L Q z k:ℝ)(i:I):raisedAx L Q z k i= -k*z^2/L^2*delta i 2:=by
  fin_cases i <;>norm_num [raisedAx,inverse,eta,delta,Fin.sum_univ_succ] <;>ring
def axionNorm(L Q z k:ℝ):ℝ:=∑i:I,raisedAx L Q z k i*(k*delta i 1)
theorem actual_null_source(L Q z k:ℝ):axionNorm L Q z k=0:=by
  unfold axionNorm
  simp_rw [actual_raised_axion]
  norm_num [Fin.sum_univ_succ,delta]
theorem actual_original_Einstein {L z:ℝ}(hl:0<L)(hz:0<z)(k φ:ℝ)(i j:I):
    Ric L (sourceQ L k φ) z i j+4/L^2*metric L (sourceQ L k φ) z i j=
      exp (2*φ)*(k*delta i 1)*(k*delta j 1)/2:=by
  rw [actual_Ricci hl hz]
  unfold sourceQ
  field_simp [hl.ne'] <;>ring
/-- Axion flux depends on the radial coordinate only and has only
the v component. The determinant is the literal original metric
determinant; its value is not needed to prove divergence zero. -/
def axionFlux(L Q φ k:ℝ)(p:I→ℝ)(i:I):ℝ:=
    sqrt (abs (Matrix.det (fun a b=>metric L Q (p 0) a b:Matrix I I ℝ)))*
      exp (2*φ)*raisedAx L Q (p 0) k i
theorem actual_axion_equation(L Q φ k:ℝ)(p:I→ℝ)(i:I):
    HasDerivAt (fun t=>axionFlux L Q φ k (replace p i t) i) 0 (p i):=by
  by_cases E:i=2
  · subst i;simp [axionFlux,replace,actual_raised_axion,delta];exact hasDerivAt_const _ _
  · simp [axionFlux,actual_raised_axion,delta,E];exact hasDerivAt_const _ _
theorem actual_constant_dilaton_source(L Q φ z k:ℝ):
    exp (2*φ)*axionNorm L Q z k=0:=by rw [actual_null_source,mul_zero]
#print axioms actual_Ricci
#print axioms actual_original_Einstein
#print axioms actual_axion_equation
#print axioms actual_constant_dilaton_source
end AdS5CFT4.Gauge.NullAxion
