import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Diagonal
import Mathlib.Data.Fintype.Powerset
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic
noncomputable section
namespace AdS5CFT4.Moduli.ForwardMultiplet
open Matrix Finset
open scoped Matrix BigOperators
abbrev Mode:=Fin 2×Fin 4
abbrev State:=Finset Mode
abbrev Op:=Matrix State State ℂ
abbrev Spin:=Matrix (Fin 2) (Fin 2) ℂ
-- Ordered exterior basis for the two distinct physical massless momenta.
def rank (i:Mode):ℕ:=4*i.1.val+i.2.val
def sign (i:Mode)(S:State):ℂ:=(-1:ℂ)^((S.filter (fun j=>rank j<rank i)).card)
lemma sign_nonzero(i:Mode)(S:State):sign i S≠0:=pow_ne_zero _ (by norm_num)
lemma sign_square(i:Mode)(S:State):sign i S*sign i S=1:=by
 unfold sign
 rw [←pow_add,←two_mul,pow_mul]
 norm_num

def creator(i:Mode):Op:=fun S T=>if i∈S ∧ T=S.erase i then sign i T else 0
def annihilator(i:Mode):Op:=(creator i)ᵀ
def number(i:Mode):Op:=diagonal (fun S:State=>if i∈S then 1 else 0)
theorem physical_state_count:Fintype.card State=256:=by rw [Fintype.card_finset];norm_num [Mode,Fintype.card_prod]
-- Actual diagonal number from the signed sparse matrices, not a
-- commutant/irreducibility axiom.
theorem actual_number(i:Mode):creator i*annihilator i=number i:=by
 classical
 ext S T
 by_cases hs:i∈S
 · have E:(creator i*annihilator i) S T=sign i (S.erase i)*creator i T (S.erase i):=by
    rw [Matrix.mul_apply]
    simp only [annihilator,Matrix.transpose_apply]
    have H(U:State):creator i S U*creator i T U=(if U=S.erase i then sign i U*creator i T U else 0):=by
     by_cases h:U=S.erase i <;>simp [creator,hs,h]
    simp_rw [H]
    simp
   rw [E]
   unfold number
   rw [Matrix.diagonal_apply]
   by_cases ht:i∈T
   · by_cases eq:S=T
     · subst T;simp [creator,hs,sign_square]
     · have H:S.erase i≠T.erase i:=fun he=>eq ((insert_erase hs).symm.trans ((congrArg (insert i) he).trans (insert_erase ht)))
       simp [creator,hs,ht,eq,H]
   · have eq:S≠T:=fun h=>ht (h ▸ hs)
     simp [creator,eq,ht]
 · rw [Matrix.mul_apply]
   simp [creator,hs,number,Matrix.diagonal_apply]

theorem actual_commutant(A:Op)(hc:∀i,A*creator i=creator i*A)
 (ha:∀i,A*annihilator i=annihilator i*A):∃c:ℂ,A=c•(1:Op):=by
 classical
 have H(i:Mode):A*number i=number i*A:=by
  rw [←actual_number i,←mul_assoc,hc i,mul_assoc,ha i,←mul_assoc]
 have off(S T:State)(ne:S≠T):A S T=0:=by
  have Q:∃i:Mode,¬(i∈S↔i∈T):=Classical.not_forall.mp (fun h=>ne (Finset.ext h))
  obtain ⟨i,hi⟩:=Q
  have E:=congrArg (fun X:Op=>X S T) (H i)
  unfold number at E
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul] at E
  by_cases hs:i∈S <;>by_cases ht:i∈T
  · exact False.elim (hi (by simp [hs,ht]))
  · simpa [hs,ht] using E.symm
  · simpa [hs,ht] using E
  · exact False.elim (hi (by simp [hs,ht]))
 have Di:A=diagonal (fun S:State=>A S S):=by
  ext S T
  by_cases e:S=T
  · subst T;simp
  · simp [Matrix.diagonal_apply,e,off S T e]
 have link(i:Mode)(S:State)(hi:i∉S):A (insert i S) (insert i S)=A S S:=by
  have E:=congrArg (fun X:Op=>X (insert i S) S) (hc i)
  rw [Di] at E
  rw [Matrix.diagonal_mul,Matrix.mul_diagonal] at E
  have C:creator i (insert i S) S=sign i S:=by simp [creator,hi]
  rw [C] at E
  exact mul_right_cancel₀ (sign_nonzero i S) (E.trans (mul_comm _ _))
 have same(S:State):A S S=A ∅ ∅:=by
  induction S using Finset.induction_on with
  | empty=>rfl
  | @insert i S hi IH=>exact (link i S hi).trans IH
 refine ⟨A ∅ ∅,?_⟩
 ext S T
 by_cases e:S=T
 · subst T;simp [Matrix.one_apply,Matrix.smul_apply,smul_eq_mul,same]
 · simp [Matrix.one_apply,Matrix.smul_apply,smul_eq_mul,e,off S T e]

def comm(A B:Op):Op:=A*B-B*A
def mix(O:Mode→Op)(lam:Spin)(α:Fin 2)(a:Fin 4):Op:=lam α 0•O (0,a)+lam α 1•O (1,a)
def spinDet(lam:Spin):ℂ:=lam 0 0*lam 1 1-lam 0 1*lam 1 0
lemma comm_mix(A:Op)(O:Mode→Op)(lam:Spin)(α:Fin 2)(a:Fin 4):
 comm A (mix O lam α a)=lam α 0•comm A (O (0,a))+lam α 1•comm A (O (1,a)):=by
 simp only [comm,mix,mul_add,add_mul,mul_smul_comm,smul_mul_assoc,smul_sub]
 module
lemma actual_invert_mix(a b c d:ℂ)(X Y:Op)(hn:a*d-b*c≠0)
 (h0:a•X+b•Y=0)(h1:c•X+d•Y=0):X=0 ∧ Y=0:=by
 have E:(a*d-b*c)•X=0:=by
  calc _=d•(a•X+b•Y)-b•(c•X+d•Y):=by module
       _=0:=by rw [h0,h1];simp
 have F:(a*d-b*c)•Y=0:=by
  calc _=a•(c•X+d•Y)-c•(a•X+b•Y):=by module
       _=0:=by rw [h0,h1];simp
 exact ⟨(smul_eq_zero.mp E).resolve_left hn,(smul_eq_zero.mp F).resolve_left hn⟩
theorem restore_each_mode(A:Op)(O:Mode→Op)(lam:Spin)(det:spinDet lam≠0)
 (h:∀α a,comm A (mix O lam α a)=0):∀i,comm A (O i)=0:=by
 rintro ⟨p,a⟩
 have F:=h 0 a
 have G:=h 1 a
 rw [comm_mix] at F G
 have Q:=actual_invert_mix _ _ _ _ _ _ det F G
 fin_cases p
 · exact Q.1
 · exact Q.2
-- On the real noncollinear massless slice both spinor determinants
-- are nonzero. hq/hb are the physical projected forward Ward premises.
theorem actual_forward_species_scalar(A:Op)(lam lt:Spin)(hd:spinDet lam≠0)(ht:spinDet lt≠0)
 (hq:∀α a,comm A (mix creator lam α a)=0)
 (hb:∀α a,comm A (mix annihilator lt α a)=0):∃c:ℂ,A=c•(1:Op):=by
 apply actual_commutant A
 · intro i;exact sub_eq_zero.mp (restore_each_mode A creator lam hd hq i)
 · intro i;exact sub_eq_zero.mp (restore_each_mode A annihilator lt ht hb i)
#print axioms physical_state_count
#print axioms actual_number
#print axioms actual_commutant
#print axioms restore_each_mode
#print axioms actual_forward_species_scalar
end AdS5CFT4.Moduli.ForwardMultiplet
