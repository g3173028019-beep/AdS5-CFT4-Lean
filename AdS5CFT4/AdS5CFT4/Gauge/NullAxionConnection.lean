import AdS5CFT4.Gauge.NullAxionMetric
noncomputable section
namespace AdS5CFT4.Gauge.NullAxion
open Matrix Real
def Γ(L Q z:ℝ)(k a b:I):ℝ:=
    (∑j:I,inverse L Q z k j*(coordD (fun t=>metric L Q t j b) z a+
      coordD (fun t=>metric L Q t j a) z b-coordD (fun t=>metric L Q t a b) z j))/2
def coeff(L Q z:ℝ)(k a b:I):ℝ:=
    -(delta k b*delta a 0+delta k a*delta b 0-eta a b*delta k 0)/z-
      Q*z/L^2*delta k 2*(delta a 0*delta b 1+delta b 0*delta a 1)

/-- An inverse–background contraction captures the genuine
additional null wave connection without a 125-row expansion. -/
theorem inv_eta {L Q z:ℝ}(hl:0<L)(k b:I):
    (∑j:I,inverse L Q z k j*eta j b)=
      z^2/L^2*delta k b+Q*z^4/L^4*delta k 2*delta b 1:=by
  fin_cases k <;>fin_cases b <;>norm_num [inverse,eta,delta,Fin.sum_univ_succ] <;>ring
theorem inv_zero(L Q z:ℝ)(k:I):
    inverse L Q z k 0=z^2/L^2*delta k 0:=by
  fin_cases k <;>norm_num [inverse,eta,delta] <;>ring
theorem actual_connection {L Q z:ℝ}(hl:0<L)(hz:0<z)(k a b:I):
    Γ L Q z k a b=coeff L Q z k a b:=by
  unfold Γ
  simp_rw [actual_partial hz,dMetric]
  have E:(∑j:I,inverse L Q z k j*
      (delta a 0*(-2*L^2/z^3*eta j b)+delta b 0*(-2*L^2/z^3*eta j a)-
        delta j 0*(-2*L^2/z^3*eta a b)))=
      (-2*L^2/z^3)*(delta a 0*(∑j:I,inverse L Q z k j*eta j b)+
        delta b 0*(∑j:I,inverse L Q z k j*eta j a)-
        eta a b*inverse L Q z k 0):=by
    simp_rw [show ∀j:I,inverse L Q z k j*
      (delta a 0*(-2*L^2/z^3*eta j b)+delta b 0*(-2*L^2/z^3*eta j a)-
        delta j 0*(-2*L^2/z^3*eta a b))=
      (-2*L^2/z^3)*(delta a 0*(inverse L Q z k j*eta j b)+
        delta b 0*(inverse L Q z k j*eta j a)-
        eta a b*(delta j 0*inverse L Q z k j)) by intro j;ring]
    rw [←Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_add_distrib]
    simp [←Finset.mul_sum,delta,Finset.sum_ite_eq']
  rw [E,inv_eta hl,inv_eta hl,inv_zero]
  unfold coeff
  field_simp [hl.ne',hz.ne'] <;>ring
#print axioms actual_connection
end AdS5CFT4.Gauge.NullAxion
