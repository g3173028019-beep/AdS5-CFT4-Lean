import AdS5CFT4.SUSY.RNoetherScalarVariation
/-! The actual scalar part of the selected R Noether current
from the original gauge trace first variation. In our
normalization the boson coefficient is +1/4.
Only the four true derivatives remain in the boundary. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.ClassicalSYM.RNoether
open AdS5CFT4.Gauge
variable {R:Type*}[CommRing R][Algebra ℂ R]{N:ℕ}
def kR(R:Type*)[CommRing R][Algebra ℂ R]:R:=algebraMap ℂ R (1/4:ℂ)
lemma four_kR:(4:R)*kR R=1:=by
 unfold kR;rw [←map_ofNat (algebraMap ℂ R) 4,←map_mul];norm_num
def rWeight:Label→R:=Gauge.weight (lorentzWeight (R:=R))
def scalarCurrent(p:Chart R)(C:Bosons N R)(a b:ScalarLabel)(μ:Space):R:=
 lorentzWeight μ*(pair (coupled p C (.inl μ) (C (.inr a))) (C (.inr b))-
    pair (coupled p C (.inl μ) (C (.inr b))) (C (.inr a)))

lemma boundary_rot_sum(p:Chart R)(C:Bosons N R)(a b:ScalarLabel)(h:a≠b)(i:Label):
 (∑j:Label,rWeight i*rWeight j*baseD p i (pair (tensor p C i j) (rot a b C j)))=
 rWeight i*baseD p i (pair (tensor p C i (.inr a)) (C (.inr b))-
                     pair (tensor p C i (.inr b)) (C (.inr a))):=by
 have ne:(Sum.inr a:Label)≠Sum.inr b:=by simpa using h
 have E(j:Label):rWeight i*rWeight j*baseD p i (pair (tensor p C i j) (rot a b C j))=
  (if j=.inr a then rWeight i*baseD p i (pair (tensor p C i (.inr a)) (C (.inr b))) else 0)+
  (if j=.inr b then -(rWeight i*baseD p i (pair (tensor p C i (.inr b)) (C (.inr a)))) else 0):=by
  unfold rot
  by_cases ha:j=.inr a
  · subst j;simp [ne,rWeight,Gauge.weight]
  · by_cases hb:j=.inr b
    · subst j;simp [Ne.symm ne,rWeight,Gauge.weight,pair]
    · simp [ha,hb,pair]
 simp_rw [E,Finset.sum_add_distrib]
 rw [Finset.sum_ite_eq' _ _ _,Finset.sum_ite_eq' _ _ _]
 simp [map_sub,mul_sub,sub_eq_add_neg] <;> ring

theorem actual_scalar_current_boundary(p:Chart R)(C:Bosons N R)(a b:ScalarLabel)(h:a≠b):
 boundary p (kR R) rWeight C (rot a b C)=∑μ:Space,p.partialD μ (scalarCurrent p C a b μ):=by
 unfold boundary
 rw [four_kR,one_mul]
 simp_rw [boundary_rot_sum p C a b h]
 rw [Fintype.sum_sum_type]
 simp only [baseD,Sum.elim_inl,Sum.elim_inr,AddMonoidHom.zero_apply,mul_zero,Finset.sum_const_zero,add_zero]
 apply Finset.sum_congr rfl;intro μ _
 rw [tensor_internal_right,tensor_internal_right]
 unfold scalarCurrent rWeight Gauge.weight
 change lorentzWeight μ*p.partialD μ _=p.partialD μ (lorentzWeight μ*_)
 unfold lorentzWeight
 by_cases h0:μ=0 <;>simp [h0]

theorem actual_scalar_current_Euler(p:Chart R)(C:Bosons N R)(a b:ScalarLabel)(h:a≠b):
 (∑μ:Space,p.partialD μ (scalarCurrent p C a b μ))=bulk p (kR R) rWeight C (rot a b C):=by
 rw [←actual_scalar_current_boundary p C a b h]
 exact scalar_R_Noether_bulk p C _ rWeight a b h (by simp [rWeight,Gauge.weight])
#print axioms actual_scalar_current_boundary
#print axioms actual_scalar_current_Euler
end AdS5CFT4.SUSY.ClassicalSYM.RNoether
