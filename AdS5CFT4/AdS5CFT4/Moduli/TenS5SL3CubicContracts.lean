import AdS5CFT4.Moduli.TenS5SL3GaugeMonomial
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
noncomputable section
namespace AdS5CFT4.Moduli.ChiralSL3
open Finset Matrix ChiralTTGeometry ChiralE6
open scoped Matrix BigOperators
def epsContract(A:Mat3)(p q r:Tri):ℝ:=∑a:Tri,(∑b:Tri,(∑c:Tri,(eps3Z a b c:ℝ)*A c r)*A b q)*A a p
/-- True finite 3-index alternating tensor contraction. -/
theorem actual_epsContract_det(A:Mat3)(p q r:Tri):epsContract A p q r=A.det*(eps3Z p q r:ℝ):=by
 fin_cases p <;>fin_cases q <;>fin_cases r <;>norm_num [epsContract,eps3Z,order3Z,Fin.sum_univ_succ,Matrix.det_fin_three] <;>ring
def dualContract(A B:Mat3)(p q:Tri):ℝ:=∑a:Tri,(∑b:Tri,(if a=b then (1:ℝ) else 0)*B b q)*A a p
/-- Actual I/J dual multiplicity pairing PᵀQ=1. -/
theorem actual_dualContract(A B:Mat3)(sym:Aᵀ=A)(inv:A*B=1)(p q:Tri):dualContract A B p q=if p=q then 1 else 0:=by
 have T(a:Tri):A a p=A p a:=by have H:=congrArg (fun M:Mat3=>M p a) sym;exact H
 unfold dualContract
 have E(a:Tri):(∑b:Tri,(if a=b then (1:ℝ) else 0)*B b q)=B a q:=by
   rw [sum_eq_single a]
   · simp
   · intro b _ hb;simp [Ne.symm hb]
   · simp
 simp_rw [E,T]
 calc _=(A*B) p q:=by rw [Matrix.mul_apply];apply sum_congr rfl;intro a _;ring
      _=_:=by rw [inv];simp [Matrix.one_apply]
def axisPairGood(m:Tri×Tri)(a b:Axis):Prop:=(a<3∧3≤b∧m.1=subAxis a∧m.2=subAxis b)∨(b<3∧3≤a∧m.1=subAxis b∧m.2=subAxis a)
instance(m:Tri×Tri)(a b:Axis):Decidable (axisPairGood m a b):=by unfold axisPairGood;infer_instance
lemma actual_sectorPairD(m:Tri×Tri)(a b:Axis)(p q:Tri):sectorPairD m (a,p) (b,q)=if axisPairGood m a b∧p=q then 1 else 0:=by
 unfold sectorPairD axisPairGood
 by_cases ha:a<3 <;>by_cases hb:b<3
 · simp [ha,hb,not_le.mpr ha,not_le.mpr hb,and_assoc]
 · simp [ha,hb,not_le.mpr ha,le_of_not_gt hb,and_assoc]
 · simp [ha,hb,le_of_not_gt ha,not_le.mpr hb,and_assoc]
 · simp [ha,hb,le_of_not_gt ha,le_of_not_gt hb,and_assoc]
/-- Factor fixed axial coefficient out of true multiplicity sum. -/
lemma actual_eps_factor(e:ℝ)(A:Mat3)(p q r:Tri):(∑a:Tri,(∑b:Tri,(∑c:Tri,e*(eps3Z a b c:ℝ)*A c r)*A b q)*A a p)=e*epsContract A p q r:=by
 unfold epsContract;simp_rw [Finset.sum_mul,Finset.mul_sum]
 apply sum_congr rfl;intro a _;apply sum_congr rfl;intro b _;apply sum_congr rfl;intro c _;ring
#print axioms actual_epsContract_det
#print axioms actual_dualContract
#print axioms actual_sectorPairD
#print axioms actual_eps_factor
end AdS5CFT4.Moduli.ChiralSL3
