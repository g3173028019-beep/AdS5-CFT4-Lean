import AdS5CFT4.Protected.IIBInternalProduct
import Mathlib.Basic.Complex.Basic
/-! Original complex G3 Hodge kinetic norm in the diagonal AdS5×S5
coordinate frame. Each increasing component occurs once (equivalent
to 1/3! full contraction). The actual derivative of φ(x)ω(y) has two
orthogonal bidegrees. This gives the scalar kinetic coefficient from
the actual internal two-form norm with no assumption about its mass.
RR Chern–Simons mass shifts and overall IIB action normalization are
separate from this metric contraction. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.ThreeForm
open Finset Complex
open scoped BigOperators
def timeSign(I:Slot):ℝ:=if (0:Idx)∈I then -1 else 1
def normA(a:ℝ)(p:ℕ)(C:Coeff):ℝ:=
 ∑I:Slot,if I.card=p then timeSign I*normSq (C I)/(a^2)^p else 0
def normS(b:ℝ)(q:ℕ)(C:Coeff):ℝ:=
 ∑J:Slot,if J.card=q then normSq (C J)/(b^2)^q else 0
-- In the actual split coordinate basis, a three-form has increasing
-- subsets I,J with total degree three. Diagonal inverse metrics give
-- precisely the indicated real coefficient. 
def metricNorm(a b:ℝ)(G:Slot→Slot→ℂ):ℝ:=
 ∑I:Slot,∑J:Slot,if I.card+J.card=3 then
 timeSign I*normSq (G I J)/((a^2)^I.card*(b^2)^J.card) else 0
lemma point_orthogonal(a b:ℝ)(A B C D:Coeff)(I J:Slot):
 (if I.card+J.card=3 then timeSign I*
   normSq ((if I.card=1 ∧ J.card=2 then A I*B J else 0)+
     (if I.card=0 ∧ J.card=3 then C I*D J else 0))/((a^2)^I.card*(b^2)^J.card) else 0)=
 (if I.card=1 then timeSign I*normSq (A I)/(a^2)^1 else 0)*
  (if J.card=2 then normSq (B J)/(b^2)^2 else 0)+
 (if I.card=0 then timeSign I*normSq (C I)/(a^2)^0 else 0)*
  (if J.card=3 then normSq (D J)/(b^2)^3 else 0):=by
 by_cases H:I.card=1 ∧ J.card=2
 · have N:¬(I.card=0 ∧ J.card=3):=by omega
   have L:I.card≠0:=by omega
   simp [H,H.1,H.2,N,L,Complex.normSq_mul,div_mul_div_comm]
   <;>ring
 by_cases H':I.card=0 ∧ J.card=3
 · have L:I.card≠1:=by omega
   simp [H,H',H'.1,H'.2,L,Complex.normSq_mul,div_mul_div_comm] <;>ring
 by_cases I1:I.card=1 <;>by_cases I0:I.card=0 <;>by_cases J2:J.card=2 <;>by_cases J3:J.card=3 <;>
   simp_all [Complex.normSq_mul]
/-- Actual original G=d(φW) metric contraction; the two terms are
not separated in advance in the ten-dimensional norm on the left. -/
theorem original_kinetic_split(L:ℝ)(phi:Chart→ℂ)(W:Field)(x:ProductChart)
 (hφ:DifferentiableAt ℝ phi x.1)(hW:smoothAt W x.2):
 metricNorm (aScale L x.1) (sScale L x.2)
   (fun I J=>d10 (productField 0 2 (scalarForm phi) W) x I J)=
 normA (aScale L x.1) 1 (d5 (scalarForm phi) x.1)*normS (sScale L x.2) 2 (W x.2)+
 normA (aScale L x.1) 0 (scalarForm phi x.1)*normS (sScale L x.2) 3 (d5 W x.2):=by
 unfold metricNorm
 simp_rw [internal_potential phi W x _ _ hφ hW]
 unfold internalG productField
 simp_rw [point_orthogonal,Finset.sum_add_distrib,←Finset.mul_sum]
 unfold normA normS
 rw [←Finset.sum_mul,←Finset.sum_mul]
end AdS5CFT4.Protected.KK.ThreeForm
#print axioms AdS5CFT4.Protected.KK.ThreeForm.original_kinetic_split
