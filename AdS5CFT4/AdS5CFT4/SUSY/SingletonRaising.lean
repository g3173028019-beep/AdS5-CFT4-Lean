import AdS5CFT4.SUSY.SingletonRadialAdjoints
import AdS5CFT4.SUSY.SingletonPhysicalLetters

/-! Genuine one-site raising operators and their measured
occupation action. Translation adds one undotted and one
dotted boson; the two Poincare supercharges exchange exactly
one fermion label with an undotted boson or add a label with
a dotted boson, respectively. -/
noncomputable section
namespace AdS5CFT4.SUSY.Singleton
open Finset

def P(i j:Fin 2):Op:=bCreate (.inl i)*bCreate (.inr j)
def Q(i:Fin 2)(a:Fin 4):Op:=bCreate (.inl i)*fAnnih a
def Qbar(i:Fin 2)(a:Fin 4):Op:=bCreate (.inr i)*fCreate a

def K(i j:Fin 2):Op:=bAnnih (.inr j)*bAnnih (.inl i)
def S(i:Fin 2)(a:Fin 4):Op:=fCreate a*bAnnih (.inl i)
def Sbar(i:Fin 2)(a:Fin 4):Op:=fAnnih a*bAnnih (.inr i)

theorem P_adjoint(i j:Fin 2):Adj (P i j) (K i j):=
 adj_mul (boson_adjoint _) (boson_adjoint _)
theorem Q_adjoint(i:Fin 2)(a:Fin 4):Adj (Q i a) (S i a):=
 adj_mul (boson_adjoint _) (adj_symm (fermion_adjoint _))
theorem Qbar_adjoint(i:Fin 2)(a:Fin 4):Adj (Qbar i a) (Sbar i a):=
 adj_mul (boson_adjoint _) (fermion_adjoint _)

def aStep(i:Fin 2):BI→₀ℕ:=Finsupp.single (.inl i) 1
def bStep(j:Fin 2):BI→₀ℕ:=Finsupp.single (.inr j) 1

theorem P_basis(i j:Fin 2)(m:BI→₀ℕ)(s:Finset (Fin 4)):
 P i j (basis (m,s))=basis (m+bStep j+aStep i,s):=by
 unfold P
 rw [Module.End.mul_apply,create_basis,create_basis]
 rfl

theorem Q_basis(i:Fin 2)(a:Fin 4)(m:BI→₀ℕ)(s:Finset (Fin 4))(h:a∉s):
 Q i a (basis (m,Insert.insert a s))=
 fermSign a s • basis (m+aStep i,s):=by
 unfold Q
 rw [Module.End.mul_apply,fAnnih_basis_present a m _ (mem_insert_self _ _),
    erase_insert h,map_smul,create_basis]
 rfl

theorem Qbar_basis(j:Fin 2)(a:Fin 4)(m:BI→₀ℕ)(s:Finset (Fin 4))(h:a∉s):
 Qbar j a (basis (m,s))=fermSign a s • basis (m+bStep j,Insert.insert a s):=by
 unfold Qbar
 rw [Module.End.mul_apply,fCreate_basis,map_smul,create_basis]
 rfl

lemma fermSign_ne(a:Fin 4)(s:Finset (Fin 4))(h:a∉s):fermSign a s≠0:=by
 rcases (fermSign_absent a s h).1 with H|H <;>rw [H] <;>norm_num

lemma na_sub_a(m:BI→₀ℕ)(i:Fin 2)(h:0<m (.inl i)):
 na (m-aStep i)=na m-1:=by
 unfold na aStep
 fin_cases i <;>simp [Fin.sum_univ_two,Finsupp.tsub_apply,Finsupp.single_apply] at * <;>omega

lemma nb_sub_b(m:BI→₀ℕ)(i:Fin 2)(h:0<m (.inr i)):
 nb (m-bStep i)=nb m-1:=by
 unfold nb bStep
 fin_cases i <;>simp [Fin.sum_univ_two,Finsupp.tsub_apply,Finsupp.single_apply] at * <;>omega

lemma na_sub_b(m:BI→₀ℕ)(i:Fin 2):na (m-bStep i)=na m:=by
 simp [na,bStep,Finsupp.tsub_apply,Finsupp.single_apply]

lemma nb_sub_a(m:BI→₀ℕ)(i:Fin 2):nb (m-aStep i)=nb m:=by
 simp [nb,aStep,Finsupp.tsub_apply,Finsupp.single_apply]

lemma positive_a(m:BI→₀ℕ)(h:0<na m):∃i:Fin 2,0<m (.inl i):=by
 by_contra! H
 have H0:=H 0;have H1:=H 1
 unfold na at h
 rw [Fin.sum_univ_two] at h
 omega

lemma positive_b(m:BI→₀ℕ)(h:0<nb m):∃i:Fin 2,0<m (.inr i):=by
 by_contra! H
 have H0:=H 0;have H1:=H 1
 unfold nb at h
 rw [Fin.sum_univ_two] at h
 omega

lemma recover_a(m:BI→₀ℕ)(i:Fin 2)(h:0<m (.inl i)):
 m-aStep i+aStep i=m:=
 Finsupp.sub_add_single_one_cancel h.ne'

lemma recover_b(m:BI→₀ℕ)(i:Fin 2)(h:0<m (.inr i)):
 m-bStep i+bStep i=m:=
 Finsupp.sub_add_single_one_cancel h.ne'

lemma both_zero(m:BI→₀ℕ)(ha:na m=0)(hb:nb m=0):m=0:=by
 unfold na at ha
 unfold nb at hb
 rw [Fin.sum_univ_two] at ha hb
 ext i
 rcases i with i|i <;>fin_cases i
 · change m (.inl (0:Fin 2))=0;omega
 · change m (.inl (1:Fin 2))=0;omega
 · change m (.inr (0:Fin 2))=0;omega
 · change m (.inr (1:Fin 2))=0;omega

#print axioms P_basis
#print axioms Q_basis
#print axioms Qbar_basis
#print axioms P_adjoint
#print axioms Q_adjoint
#print axioms Qbar_adjoint
end AdS5CFT4.SUSY.Singleton
