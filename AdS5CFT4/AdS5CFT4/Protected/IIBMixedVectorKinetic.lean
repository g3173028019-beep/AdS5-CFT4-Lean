import AdS5CFT4.Protected.IIBMixedOneFormProduct
import AdS5CFT4.Protected.IIBInternalKineticSplit
/-! Actual original 10d mixed G3 norm. The two orthogonal bidegrees
produce the Maxwell kinetic and angular mass terms, with the actual
Lorentzian sign and one factor per increasing wedge slot. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.ThreeForm.MixedOne
open Finset Complex
open scoped BigOperators
lemma mixed_point_orthogonal(a b:ℝ)(A B C D:Coeff)(I J:Slot):
 (if I.card+J.card=3 then timeSign I*
   normSq ((if I.card=2 ∧ J.card=1 then A I*B J else 0)-
     (if I.card=1 ∧ J.card=2 then C I*D J else 0))/((a^2)^I.card*(b^2)^J.card) else 0)=
 (if I.card=2 then timeSign I*normSq (A I)/(a^2)^2 else 0)*
  (if J.card=1 then normSq (B J)/(b^2)^1 else 0)+
 (if I.card=1 then timeSign I*normSq (C I)/(a^2)^1 else 0)*
  (if J.card=2 then normSq (D J)/(b^2)^2 else 0):=by
 by_cases H:I.card=2 ∧ J.card=1
 · have N:¬(I.card=1 ∧ J.card=2):=by omega
   have L:I.card≠1:=by omega
   simp [H,H.1,H.2,N,L,Complex.normSq_mul,div_mul_div_comm] <;>ring
 by_cases H':I.card=1 ∧ J.card=2
 · have L:I.card≠2:=by omega
   simp [H,H',H'.1,H'.2,L,Complex.normSq_mul,div_mul_div_comm] <;>ring
 by_cases I2:I.card=2 <;>by_cases I1:I.card=1 <;>by_cases J1:J.card=1 <;>by_cases J2:J.card=2 <;>
   simp_all [Complex.normSq_mul]
theorem mixed_kinetic_split(L:ℝ)(A W:Field)(x:ProductChart)
 (hA:smoothAt A x.1)(hW:smoothAt W x.2):
 metricNorm (aScale L x.1) (sScale L x.2)
   (fun I J=>d10 (productField 1 1 A W) x I J)=
 normA (aScale L x.1) 2 (d5 A x.1)*normS (sScale L x.2) 1 (W x.2)+
 normA (aScale L x.1) 1 (A x.1)*normS (sScale L x.2) 2 (d5 W x.2):=by
 unfold metricNorm
 simp_rw [actual_potential A W x _ _ hA hW]
 unfold mixedG productField
 simp_rw [mixed_point_orthogonal,Finset.sum_add_distrib,←Finset.mul_sum]
 unfold normA normS
 rw [←Finset.sum_mul,←Finset.sum_mul]
end AdS5CFT4.Protected.KK.ThreeForm.MixedOne
#print axioms AdS5CFT4.Protected.KK.ThreeForm.MixedOne.mixed_kinetic_split
