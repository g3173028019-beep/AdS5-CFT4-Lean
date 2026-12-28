import AdS5CFT4.Protected.ExteriorSchur
import Mathlib.LinearAlgebra.Matrix.RowCol

/-! One marked determinant at arbitrary actual finite color rank:
cofactor entries are the original row-replacement minors, not
independent assumed oscillators. Each surviving full determinant
permutation produces a distinct square-free ordered-entry graph
with exactly one missing row and column. -/
noncomputable section
namespace AdS5CFT4.Protected.GiantCofactor
open Finset Matrix MvPolynomial
open scoped Classical ComplexConjugate
abbrev I(N:ℕ):=Fin N
abbrev P(N:ℕ):=Exterior.Polys N
abbrev Perm(N:ℕ):=Equiv.Perm (I N)
variable {N:ℕ}

def cofactor(a b:I N):P N:=((Exterior.entries N).updateRow a (Pi.single b 1)).det
def fiber(a b:I N):Finset (Perm N):=univ.filter (fun p=>p b=a)
def graph(b:I N)(p:Perm N):Finset (Exterior.Edge N):=(univ.erase b).image (fun i=>(p i,i))
def sign(p:Perm N):ℂ:=((p.sign:ℤ):ℂ)

lemma sign_unit(p:Perm N):conj (sign p)*sign p=1:=by
 rcases Int.units_eq_one_or p.sign with H|H <;>simp [sign,H]

lemma graph_column(b:I N)(p:Perm N):(graph b p).image Prod.snd=univ.erase b:=by
 ext j;simp [graph,Finset.image_image]

lemma graph_row(a b:I N)(p:Perm N)(H:p b=a):(graph b p).image Prod.fst=univ.erase a:=by
 ext i
 simp only [graph,Finset.image_image,Function.comp_def,Finset.mem_image,Finset.mem_erase,mem_univ,and_true]
 constructor
 · rintro ⟨j,h,rfl⟩ H'
   exact h (p.injective (H'.trans H.symm))
 · intro h
   refine ⟨p.symm i,?_,p.apply_symm_apply i⟩
   intro X
   apply h
   rw [←p.apply_symm_apply i,X,H]

lemma erase_same(a b:I N)(H:univ.erase a=(univ.erase b:Finset (I N))):a=b:=by
 by_contra h
 have J:a∈(univ.erase b:Finset (I N)):=by simp [h]
 rw [←H] at J
 simp at J

theorem graph_identifies(a b c d:I N)(p q:Perm N)(hp:p b=a)(hq:q d=c)
 (E:graph b p=graph d q):a=c ∧ b=d ∧ p=q:=by
 have B:b=d:=erase_same _ _ ((graph_column b p).symm.trans ((congrArg (Finset.image Prod.snd) E).trans (graph_column d q)))
 have A:a=c:=erase_same _ _ ((graph_row a b p hp).symm.trans ((congrArg (Finset.image Prod.fst) E).trans (graph_row c d q hq)))
 subst d
 subst c
 refine ⟨rfl,rfl,?_⟩
 apply Equiv.ext
 intro i
 by_cases hi:i=b
 · subst i;exact hp.trans hq.symm
 · have H:(p i,i)∈graph b p:=mem_image.mpr ⟨i,by simp [hi],rfl⟩
   rw [E] at H
   obtain ⟨j,_,J⟩:=mem_image.mp H
   have K:j=i:=congrArg Prod.snd J
   subst j
   exact (congrArg Prod.fst J).symm

lemma graph_monomial(b:I N)(p:Perm N):
 (∏i∈univ.erase b,(X (p i,i):P N))=monomial (Exterior.occ (graph b p)) 1:=by
 have E:(∏e∈graph b p,(X e:P N))=∏i∈univ.erase b,X (p i,i):=by
  unfold graph
  apply Finset.prod_image
  intro i _ j _ J
  exact congrArg Prod.snd J
 rw [←E]
 simpa [Exterior.occ] using MvPolynomial.prod_X_pow (R:=ℂ) (fun _ : Exterior.Edge N=>1) (graph b p)

lemma selected_product(a b:I N)(p:Perm N)(H:p b=a):
 (∏i:I N,(Exterior.entries N).updateRow a (Pi.single b 1) (p i) i)=
 ∏i∈univ.erase b,X (p i,i):=by
 rw [←Finset.prod_erase_mul _ _ (mem_univ b)]
 rw [Matrix.updateRow_apply,H,if_pos rfl,Pi.single_eq_same,mul_one]
 apply prod_congr rfl
 intro i h
 have E:i≠b:=(mem_erase.mp h).1
 have F:p i≠a:=by intro J;exact E (p.injective (J.trans H.symm))
 rw [Matrix.updateRow_apply,if_neg F]
 rfl

lemma unselected_product(a b:I N)(p:Perm N)(H:p b≠a):
 (∏i:I N,(Exterior.entries N).updateRow a (Pi.single b 1) (p i) i)=0:=by
 let j:=p.symm a
 have E:j≠b:=by intro X;apply H;rw [←X];exact p.apply_symm_apply a
 have J:p j=a:=p.apply_symm_apply a
 apply Finset.prod_eq_zero (mem_univ j)
 rw [Matrix.updateRow_apply,J,if_pos rfl,Pi.single_eq_of_ne E]

theorem actual_expansion(a b:I N):
 cofactor a b=∑p∈fiber a b,monomial (Exterior.occ (graph b p)) (sign p):=by
 rw [cofactor,Matrix.det_apply',fiber,Finset.sum_filter]
 apply Finset.sum_congr rfl
 intro p _
 by_cases H:p b=a
 · rw [if_pos H,selected_product a b p H,graph_monomial]
   have E:((p.sign:ℤ):P N)=C (sign p):=by simp [sign]
   rw [E,C_mul_monomial,mul_one]
 · rw [if_neg H,unselected_product a b p H,mul_zero]

#print axioms actual_expansion
#print axioms graph_identifies
end AdS5CFT4.Protected.GiantCofactor
