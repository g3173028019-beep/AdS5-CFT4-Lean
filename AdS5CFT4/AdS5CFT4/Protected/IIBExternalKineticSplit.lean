import AdS5CFT4.Protected.IIBInternalKineticSplit
/-! Original metric kinetic norm for the other (external two-form)
G3 sector. The true exterior derivative of B(x)Y(y) has bidegrees
(3,0),(2,1); they are orthogonal in the actual diagonal product metric.
The coefficient of the external derivative therefore is precisely
the positive internal scalar L² norm, before signed-mass factorization. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.ThreeForm
open Finset Complex
open scoped BigOperators
lemma external_point_orthogonal(a b:ℝ)(A B C D:Coeff)(I J:Slot):
 (if I.card+J.card=3 then timeSign I*
   normSq ((if I.card=3 ∧ J.card=0 then A I*B J else 0)+
     (if I.card=2 ∧ J.card=1 then C I*D J else 0))/((a^2)^I.card*(b^2)^J.card) else 0)=
 (if I.card=3 then timeSign I*normSq (A I)/(a^2)^3 else 0)*
  (if J.card=0 then normSq (B J)/(b^2)^0 else 0)+
 (if I.card=2 then timeSign I*normSq (C I)/(a^2)^2 else 0)*
  (if J.card=1 then normSq (D J)/(b^2)^1 else 0):=by
 by_cases H:I.card=3 ∧ J.card=0
 · have N:¬(I.card=2 ∧ J.card=1):=by omega
   have L:I.card≠2:=by omega
   simp [H,H.1,H.2,N,L,Complex.normSq_mul,div_mul_div_comm] <;>ring
 by_cases H':I.card=2 ∧ J.card=1
 · have L:I.card≠3:=by omega
   simp [H,H',H'.1,H'.2,L,Complex.normSq_mul,div_mul_div_comm] <;>ring
 by_cases I3:I.card=3 <;>by_cases I2:I.card=2 <;>by_cases J0:J.card=0 <;>by_cases J1:J.card=1 <;>
   simp_all [Complex.normSq_mul]
theorem original_external_kinetic_split(L:ℝ)(B:Field)(Y:Chart→ℂ)(x:ProductChart)
 (hB:smoothAt B x.1)(hY:DifferentiableAt ℝ Y x.2):
 metricNorm (aScale L x.1) (sScale L x.2)
   (fun I J=>d10 (productField 2 0 B (yField Y)) x I J)=
 normA (aScale L x.1) 3 (d5 B x.1)*normS (sScale L x.2) 0 (yField Y x.2)+
 normA (aScale L x.1) 2 (B x.1)*normS (sScale L x.2) 1 (d5 (yField Y) x.2):=by
 unfold metricNorm
 simp_rw [potential_read B Y x _ _ hB hY]
 unfold splitG productField
 simp_rw [external_point_orthogonal,Finset.sum_add_distrib,←Finset.mul_sum]
 unfold normA normS
 rw [←Finset.sum_mul,←Finset.sum_mul]
lemma scalar_internal_norm(b:ℝ)(Y:Chart→ℂ)(y:Chart):
 normS b 0 (yField Y y)=normSq (Y y):=by
 unfold normS yField
 simp [card_eq_zero]
end AdS5CFT4.Protected.KK.ThreeForm
#print axioms AdS5CFT4.Protected.KK.ThreeForm.original_external_kinetic_split
#print axioms AdS5CFT4.Protected.KK.ThreeForm.scalar_internal_norm
