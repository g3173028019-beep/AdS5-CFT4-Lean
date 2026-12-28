import AdS5CFT4.Gauge.NullAxionConnection
/-! Separate constant tensor contractions of actual Christoffel
terms. All coefficients come from the previously checked metric
connection, rather than fitting the Einstein source. -/
noncomputable section
namespace AdS5CFT4.Gauge.NullAxion
open Matrix Real
def C0(k a b:I):ℝ:= -(delta k b*delta a 0+delta k a*delta b 0-eta a b*delta k 0)
def C1(k a b:I):ℝ:= -delta k 2*(delta a 0*delta b 1+delta b 0*delta a 1)
theorem coeff_decomp(L Q z:ℝ)(k a b:I):
    coeff L Q z k a b=C0 k a b/z+(Q*z/L^2)*C1 k a b:=by
  unfold coeff C0 C1;ring
def pairing(C D:I→I→I→ℝ)(a b:I):ℝ:=∑k:I,∑j:I,C k b j*D j a k
theorem base_pair(a b:I):pairing C0 C0 a b=7*delta a 0*delta b 0-2*eta a b:=by
  fin_cases a <;>fin_cases b <;>norm_num [pairing,C0,eta,delta,Fin.sum_univ_succ]
theorem mixed_pair(a b:I):
    pairing C1 C0 a b+pairing C0 C1 a b=2*delta a 1*delta b 1:=by
  fin_cases a <;>fin_cases b <;>norm_num [pairing,C0,C1,eta,delta,Fin.sum_univ_succ]
theorem wave_pair(a b:I):pairing C1 C1 a b=0:=by
  fin_cases a <;>fin_cases b <;>norm_num [pairing,C1,delta,Fin.sum_univ_succ]
theorem actual_quadratic {L Q z:ℝ}(hl:0<L)(hz:0<z)(a b:I):
    (∑k:I,∑j:I,coeff L Q z k b j*coeff L Q z j a k)=
      (7*delta a 0*delta b 0-2*eta a b)/z^2+2*Q/L^2*delta a 1*delta b 1:=by
  simp_rw [coeff_decomp]
  have E:∀k j:I,(C0 k b j/z+Q*z/L^2*C1 k b j)*(C0 j a k/z+Q*z/L^2*C1 j a k)=
      (1/z^2)*(C0 k b j*C0 j a k)+(Q/L^2)*(C1 k b j*C0 j a k+C0 k b j*C1 j a k)+
        (Q*z/L^2)^2*(C1 k b j*C1 j a k):=by
    intro k j;field_simp [hz.ne',hl.ne'] <;>ring
  simp_rw [E,Finset.sum_add_distrib,←Finset.mul_sum]
  simp_rw [Finset.sum_add_distrib]
  change (1/z^2)*pairing C0 C0 a b+(Q/L^2)*(pairing C1 C0 a b+pairing C0 C1 a b)+
      (Q*z/L^2)^2*pairing C1 C1 a b=_
  rw [base_pair,mixed_pair,wave_pair]
  ring
#print axioms actual_quadratic
end AdS5CFT4.Gauge.NullAxion
