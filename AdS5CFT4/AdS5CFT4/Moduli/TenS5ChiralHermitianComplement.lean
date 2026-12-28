import AdS5CFT4.Moduli.TenS5ChiralHermitianSlots
noncomputable section
namespace AdS5CFT4.Moduli.ChiralHermitianGram
open Finset AdS5CFT4.Moduli.ChiralTTGeometry
open scoped BigOperators
def ordI(a b c:Axis):ℤ:=if a=b∨a=c∨b=c then 0 else
 (if b<a then -1 else 1)*(if c<a then -1 else 1)*(if c<b then -1 else 1)
def hsign(a b c:Axis):ℤ:=ordI a b c*(-1:ℤ)^(a.val+b.val+c.val)
lemma ord_cast(a b c:Axis):(ordI a b c:ℝ)=ord a b c:=by unfold ordI ord;split_ifs <;>norm_num
lemma alpha_read(A:AData)(a b c:Axis):alpha A a b c=(ordI a b c:ℝ)*A (code a b c):=by unfold alpha;rw [ord_cast]
lemma beta_read(A:AData)(a b c:Axis):beta A a b c=(hsign a b c:ℝ)*A (63-code a b c):=by unfold beta hsign;push_cast;rw [ord_cast]
def good(a b:Axis):Finset (Axis×Axis):=pairs.filter fun z=>a≠z.1∧a≠z.2∧b≠z.1∧b≠z.2
def other(a b:Axis)(z:Axis×Axis):Axis×Axis:=
 let l:List Axis:=(List.finRange 6).filter fun k=>decide (k≠a∧k≠b∧k≠z.1∧k≠z.2)
 (l.getD 0 0,l.getD 1 0)
/- Actual finite complement of the four distinct indices; Hodge
signs are opposite after complement, and the two triple masks exchange. -/
set_option maxRecDepth 6000 in
lemma actual_other:∀a b:Axis,∀z:Axis×Axis,a≠b→z∈good a b→
 other a b z∈good a b ∧ other a b (other a b z)=z ∧
 63-code a (other a b z).1 (other a b z).2=code b z.1 z.2 ∧
 63-code b (other a b z).1 (other a b z).2=code a z.1 z.2 ∧
 ordI a z.1 z.2*ordI b z.1 z.2= -(hsign a (other a b z).1 (other a b z).2*hsign b (other a b z).1 (other a b z).2):=by intro a b;fin_cases a <;>fin_cases b <;>decide
lemma bad_pair(A:AData)(a b:Axis)(z:Axis×Axis)(hz:z∈pairs)(h:z∉good a b):
 alpha A a z.1 z.2*alpha A b z.1 z.2+beta A a z.1 z.2*beta A b z.1 z.2=0:=by
 have D:¬(a≠z.1∧a≠z.2∧b≠z.1∧b≠z.2):=by intro H;exact h (mem_filter.mpr ⟨hz,H⟩)
 by_cases E1:a=z.1
 · simp [alpha,beta,ord,E1]
 by_cases E2:a=z.2
 · simp [alpha,beta,ord,E2]
 by_cases E3:b=z.1
 · simp [alpha,beta,ord,E3]
 by_cases E4:b=z.2
 · simp [alpha,beta,ord,E4]
 exact False.elim (D ⟨E1,E2,E3,E4⟩)
lemma actual_good_sum(A:AData)(a b:Axis):gram A a b=
   ∑z∈good a b,(alpha A a z.1 z.2*alpha A b z.1 z.2+beta A a z.1 z.2*beta A b z.1 z.2):=by
  unfold gram good;rw [sum_filter];apply sum_congr rfl;intro z hz
  by_cases H:a≠z.1∧a≠z.2∧b≠z.1∧b≠z.2
  · simp [H]
  · have Z:z∉good a b:=by simp [good,hz,H]
    simp [H,bad_pair A a b z hz Z]
#print axioms actual_other
#print axioms actual_good_sum
end AdS5CFT4.Moduli.ChiralHermitianGram
