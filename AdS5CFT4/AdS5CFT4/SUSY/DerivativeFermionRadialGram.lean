import AdS5CFT4.SUSY.SingletonGramAdjoint
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
/-! Actual measured free singleton derivative fermion weight.
Beisert thesis v4 Eq(3.18): |n>=(a₂†b₂†)^n/(n+1)! |Ψ>,
with |Ψ> having one a₂† and one fermionic c₄† in the chiral
oscillator convention. The denominator is (n+1)!, not n!.
The factorial Bargmann norms give exactly 1/(n+1), yielding
the relative joining coefficient of Eq(3.39). -/
noncomputable section
open BigOperators Finset
namespace AdS5CFT4.SUSY.DerivativeFermion
open Singleton
def jetOcc(n:ℕ):Occupation:=
 (Finsupp.single (Sum.inl 1) (n+1)+Finsupp.single (Sum.inr 1) n,{3})
def jet(n:ℕ):Singleton.Fock:=((n+1).factorial:ℂ)⁻¹ • Singleton.basis (jetOcc n)
def radialWeight(n:ℕ):ℝ:=1/((n:ℝ)+1)
lemma radialWeight_pos(n:ℕ):0<radialWeight n:=by unfold radialWeight;positivity
theorem actual_jet_factorials(n:ℕ):
 gramWeight (jetOcc n)=((n+1).factorial:ℝ)*(n.factorial:ℝ):=by
 unfold gramWeight jetOcc
 rw [Fintype.prod_sum_type]
 norm_num [Fin.prod_univ_two,Finsupp.single_apply,Finsupp.add_apply]
theorem actual_radial_gram(n:ℕ):gram (jet n) (jet n)=(radialWeight n:ℂ):=by
 unfold jet radialWeight
 rw [gram_smul_left,gram_smul_right,gram_basis,if_pos rfl,actual_jet_factorials]
 simp only [Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_add,Complex.ofReal_natCast,
  Complex.star_def,map_inv₀,Complex.conj_natCast,Complex.ofReal_mul]
 have E:((n+1).factorial:ℂ)=((n:ℂ)+1)*(n.factorial:ℂ):=by exact_mod_cast Nat.factorial_succ n
 rw [E]
 have H:(n.factorial:ℂ)≠0:=by exact_mod_cast Nat.factorial_ne_zero n
 have P:((n:ℂ)+1)≠0:=by exact_mod_cast (show (n:ℕ)+1≠0 by omega)
 field_simp [H,P] <;> ring
theorem joining_ratio(a b:ℕ):
 radialWeight a*radialWeight b/radialWeight (a+b+1)=
 1/((a:ℝ)+1)+1/((b:ℝ)+1):=by
 unfold radialWeight
 push_cast
 field_simp
 ring
#print axioms actual_jet_factorials
#print axioms actual_radial_gram
#print axioms joining_ratio
end AdS5CFT4.SUSY.DerivativeFermion
