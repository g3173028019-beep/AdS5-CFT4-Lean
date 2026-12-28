import AdS5CFT4.SUSY.MultiSymOccupancy
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Literal coefficient of the finite truncation of the grand
Hilbert product ∏_{a∈ℕ³}(1−ν t^a)^−1. At a specified 
coefficient ν^N t^m, only a_j≤m_j and multiplicity k≤N can
contribute. Use actual natural-coefficient multivariate
polynomials (not a floating generating-function approximation).
The all-zero atom contributes filling of the N slots. -/
noncomputable section
open MvPolynomial BigOperators
namespace AdS5CFT4.SUSY.MultiSym
abbrev HilbertPoly:=MvPolynomial (Fin 4) ℕ
def slotExp{N:ℕ}{m:Grade}(a:Atom m)(k:Fin (N+1)):Fin 4→₀ℕ:=
 Finsupp.equivFunOnFinite.symm (Fin.cases k.val (fun j:Fin 3=>k.val*(a j).val))
def slot{N:ℕ}{m:Grade}(a:Atom m)(k:Fin (N+1)):HilbertPoly:=monomial (slotExp a k) 1
def grand(N:ℕ)(m:Grade):HilbertPoly:=∏a:Atom m,∑k:Fin (N+1),slot a k
def totalExp{N:ℕ}{m:Grade}(k:Atom m→Fin (N+1)):Fin 4→₀ℕ:=∑a:Atom m,slotExp a (k a)
def targetExp(N:ℕ)(m:Grade):Fin 4→₀ℕ:= Finsupp.equivFunOnFinite.symm (Fin.cases N m)
lemma monomial_product{A:Type*}(s:Finset A)(e:A→Fin 4→₀ℕ):
 (∏a∈s,(monomial (e a) 1:HilbertPoly))=monomial (∑a∈s,e a) 1:=by
 classical
 induction s using Finset.induction_on with
 | empty=>simp
 | insert a s H ih=>
   rw [Finset.prod_insert H,Finset.sum_insert H,ih,monomial_mul_monomial,one_mul]
theorem grand_expand(N:ℕ)(m:Grade):
 grand N m=∑k:(Atom m→Fin (N+1)),monomial (totalExp k) 1:=by
 classical
 unfold grand
 rw [Fintype.prod_sum]
 apply Finset.sum_congr rfl;intro k hk
 exact monomial_product Finset.univ (fun a=>slotExp a (k a))
lemma total_count{N:ℕ}{m:Grade}(k:Atom m→Fin (N+1)):
 totalExp k 0=∑a:Atom m,(k a).val:=by simp [totalExp,Finset.sum_apply',slotExp]
lemma total_grade{N:ℕ}{m:Grade}(k:Atom m→Fin (N+1))(j:Fin 3):
 totalExp k j.succ=∑a:Atom m,(k a).val*(a j).val:=by simp [totalExp,Finset.sum_apply',slotExp]
theorem target_iff{N:ℕ}{m:Grade}(k:Atom m→Fin (N+1)):
 targetExp N m=totalExp k↔
 (∑a:Atom m,(k a).val)=N ∧ ∀j:Fin 3,(∑a:Atom m,(k a).val*(a j).val)=m j:=by
 constructor
 · intro H
   constructor
   · have E:=congrArg (fun e:Fin 4→₀ℕ=>e 0) H
     change N=totalExp k 0 at E
     rw [total_count] at E
     exact E.symm
   · intro j
     have E:=congrArg (fun e:Fin 4→₀ℕ=>e j.succ) H
     change m j=totalExp k j.succ at E
     rw [total_grade] at E
     exact E.symm
 · rintro ⟨A,B⟩
   ext i
   refine Fin.cases ?_ (fun j=>?_) i
   · change N=totalExp k 0;rw [total_count,A]
   · change m j=totalExp k j.succ;rw [total_grade,B j]
theorem grand_coefficient(N:ℕ)(m:Grade):
 (grand N m).coeff (targetExp N m)=Fintype.card (Occupancy N m):=by
 classical
 rw [grand_expand,MvPolynomial.coeff_sum]
 simp_rw [MvPolynomial.coeff_monomial,target_iff]
 rw [Fintype.card_subtype]
 simp only [Finset.sum_boole,Nat.cast_id]

/-- Any term outside the chosen exponent box must be absent in
a coefficient of grade m. This justifies finite coefficient
evaluation of the formal infinite product, independently of
convergence of an analytic Hilbert function. -/
theorem outside_atom_zero {A:Type*}[Fintype A](w:A→ℕ)(k:A→ℕ)(m:ℕ)
 (h:(∑a:A,k a*w a)=m)(a:A)(ha:m<w a):k a=0:=by
 by_contra E
 have L:k a*w a≤m:=by
  rw [←h]
  exact Finset.single_le_sum (f:=fun a=>k a*w a) (fun i hi=>Nat.zero_le _) (Finset.mem_univ a)
 have P:1≤k a:=Nat.one_le_iff_ne_zero.mpr E
 have J:w a≤k a*w a:=by simpa using Nat.mul_le_mul_right (w a) P
 exact (not_le_of_gt ha) (J.trans L)
#print axioms grand_expand
#print axioms grand_coefficient
#print axioms outside_atom_zero
end AdS5CFT4.SUSY.MultiSym
