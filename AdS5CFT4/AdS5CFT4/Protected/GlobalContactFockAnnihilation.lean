import AdS5CFT4.Protected.GlobalContactPrimaryCoincident
import Mathlib.Algebra.MvPolynomial.PDeriv
/-! Actual finite bosonic Fock polynomial, with the
annihilation operator the literal derivative. The
number-preserving part of a normal-ordered local quartic
vertex is built from two such annihilations. -/
noncomputable section
namespace AdS5CFT4.Protected.GlobalContactSpin
open MvPolynomial Finset Complex
open scoped ComplexConjugate Classical
variable {ι:Type*}[Fintype ι][DecidableEq ι]
abbrev P(ι:Type*):=MvPolynomial ι ℂ
def annih(f:ι→ℂ)(Q:P ι):P ι:=∑i,C (f i)*pderiv i Q
def create(f:ι→ℂ):P ι:=∑i,C (conj (f i))*X i
def localNumberPreserving(f:ι→ℂ)(Q:P ι):P ι:=
 6*(create f)^2*annih f (annih f Q)

lemma annih_add(f:ι→ℂ)(L R:P ι):annih f (L+R)=annih f L+annih f R:=by
 simp [annih,mul_add,sum_add_distrib]
lemma annih_sum{α:Type*}(f:ι→ℂ)(s:Finset α)(Q:α→P ι):
 annih f (∑a∈s,Q a)=∑a∈s,annih f (Q a):=by
 simp only [annih,map_sum,mul_sum]
 rw [sum_comm]
lemma annih_C(f:ι→ℂ)(a:ℂ):annih f (C a)=0:=by simp [annih,pderiv_C]
lemma annih_X(f:ι→ℂ)(a:ι):annih f (X a)=C (f a):=by
 unfold annih
 simp [pderiv_X,Pi.single_apply]
lemma annih_mul(f:ι→ℂ)(L R:P ι):
 annih f (L*R)=annih f L*R+L*annih f R:=by
 unfold annih
 simp_rw [pderiv_mul,mul_add,sum_add_distrib]
 rw [Finset.sum_mul,Finset.mul_sum]
 apply congrArg₂ (·+·)
 · apply sum_congr rfl;intro i _;ring
 · apply sum_congr rfl;intro i _;ring

theorem actual_double_annih(f:ι→ℂ)(a b:ι)(c:ℂ):
 annih f (annih f (C c*X a*X b))=C (2*c*f a*f b):=by
 simp only [annih_add,annih_mul,annih_C,annih_X,zero_mul,mul_zero,zero_add,add_zero]
 simp only [←map_mul,←map_add]
 congr 1;ring

#print axioms actual_double_annih
end AdS5CFT4.Protected.GlobalContactSpin
