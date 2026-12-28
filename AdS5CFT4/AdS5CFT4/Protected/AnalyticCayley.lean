import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic
/-! The internal two-by-two determinant differential on the actual
four-variable polynomial ring. This is the harmonic descendant
operator used by the top component of analytic half-BPS superspace. -/
noncomputable section
namespace AdS5CFT4.Protected.Analytic
open MvPolynomial
abbrev HP:=MvPolynomial (Fin 4) ℂ
def entry (y:Fin 4→ℂ)(i:Fin 4):HP:=X i+C (y i)
def hdet(y:Fin 4→ℂ):HP:=entry y 0*entry y 3-entry y 1*entry y 2
def d(i:Fin 4)(f:HP):HP:=pderiv i f
lemma d_eq(i:Fin 4)(f:HP):pderiv i f=d i f:=rfl
def cayley(f:HP):HP:=d 0 (d 3 f)-d 1 (d 2 f)
@[simp] lemma dentry(y:Fin 4→ℂ)(i j:Fin 4):d i (entry y j)=if i=j then 1 else 0:=by
 classical
 unfold d entry
 by_cases h:i=j
 · subst j;simp [pderiv_C]
 · simp [pderiv_C,h,Ne.symm h]
lemma ddet0(y:Fin 4→ℂ):d 0 (hdet y)=entry y 3:=by unfold hdet d; simp only [map_sub,pderiv_mul,d_eq,dentry];norm_num
lemma ddet3(y:Fin 4→ℂ):d 3 (hdet y)=entry y 0:=by unfold hdet d; simp only [map_sub,pderiv_mul,d_eq,dentry];norm_num
lemma ddet1(y:Fin 4→ℂ):d 1 (hdet y)= -entry y 2:=by unfold hdet d; simp only [map_sub,pderiv_mul,d_eq,dentry];norm_num
lemma ddet2(y:Fin 4→ℂ):d 2 (hdet y)= -entry y 1:=by unfold hdet d; simp only [map_sub,pderiv_mul,d_eq,dentry];norm_num
lemma cayley_det(y:Fin 4→ℂ):cayley (hdet y)=2:=by
 rw [cayley,ddet3,ddet2];unfold d;rw [map_neg,←d,←d,dentry,dentry];norm_num
lemma cofactor_identity(y:Fin 4→ℂ):d 0 (hdet y)*d 3 (hdet y)-d 1 (hdet y)*d 2 (hdet y)=hdet y:=by
 rw [ddet0,ddet3,ddet1,ddet2];unfold hdet;ring
lemma dmul(i:Fin 4)(f g:HP):d i (f*g)=d i f*g+f*d i g:=pderiv_mul
lemma dpow(i:Fin 4)(f:HP)(n:ℕ):d i (f^n)=(n:HP)*f^(n-1)*d i f:=pderiv_pow
@[simp] lemma dn(i:Fin 4)(n:ℕ):d i (n:HP)=0:=(pderiv i).map_natCast n
lemma dneg(i:Fin 4)(f:HP):d i (-f)= -d i f:=(pderiv i).map_neg f
/-- Exact shifted Cayley identity at every nonnegative integer charge ≥1. -/
-- The actual differential power identity, with no division of polynomials.
theorem cayley_power(y:Fin 4→ℂ)(n:ℕ):cayley ((hdet y)^(n+1))=(n+1:HP)*(n+2:HP)*(hdet y)^n:=by
 cases n with
 | zero=>simpa using cayley_det y
 | succ n=>
   rw [cayley,dpow,dpow,dmul,dmul,dmul,dmul]
   simp only [dn,zero_mul,zero_add,Nat.add_sub_cancel,Nat.succ_sub_one]
   rw [dpow,dpow,ddet3,ddet0,ddet2,ddet1,dneg]
   simp only [dentry,if_pos rfl,if_neg (by decide: (0:Fin 4)≠3),if_neg (by decide:(1:Fin 4)≠2)]
   push_cast
   simp only [Nat.succ_sub_one,pow_succ]
   unfold hdet
   ring
lemma cayley_product(f g:HP):cayley (f*g)=cayley f*g+f*cayley g+
 (d 0 f*d 3 g+d 3 f*d 0 g-d 1 f*d 2 g-d 2 f*d 1 g):=by
 unfold cayley
 rw [dmul,dmul]
 unfold d
 simp only [map_add,pderiv_mul]
 ring
end AdS5CFT4.Protected.Analytic
#print axioms AdS5CFT4.Protected.Analytic.cayley_power
#print axioms AdS5CFT4.Protected.Analytic.cayley_product
