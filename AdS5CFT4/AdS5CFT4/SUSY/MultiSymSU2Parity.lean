import AdS5CFT4.SUSY.MultiSymCenterSplit
import Mathlib.LinearAlgebra.Dimension.Finrank

/-! Exact traceless SU(2) three-complex-scalar diagonal branch.
The real Weyl action after center separation flips all three
relative variables. At any specified multidegree the coordinate
ring has a unique monomial iff the total degree is even;
otherwise there is no invariant monomial. This is finite rank
and does not rely on a grand U(N) formula. -/
noncomputable section
open BigOperators MvPolynomial
namespace AdS5CFT4.SUSY.MultiSym
abbrev SU2Poly:=MvPolynomial (Fin 3) ℂ
def relSign:SU2Poly→ₐ[ℂ]SU2Poly:=aeval (fun i=> -X i)
def SU2Exp(m:Grade):Fin 3→₀ℕ:=Finsupp.equivFunOnFinite.symm m
def SU2Mono(m:Grade):SU2Poly:=monomial (SU2Exp m) 1
def totalDegree(m:Grade):ℕ:=m 0+m 1+m 2
lemma mono_form(m:Grade):SU2Mono m=X 0^(m 0)*X 1^(m 1)*X 2^(m 2):=by
 unfold SU2Mono
 rw [monic_monomial_eq,Finsupp.prod_fintype]
 · simp [SU2Exp,Fin.prod_univ_three,mul_assoc]
 · intro i;simp
lemma sign_mono(m:Grade):relSign (SU2Mono m)=((-1:ℂ)^totalDegree m) • SU2Mono m:=by
 rw [mono_form,map_mul,map_mul,map_pow,map_pow,map_pow]
 simp only [relSign,aeval_X]
 have E(i:Fin 3)(n:ℕ):(-X i:SU2Poly)^n=((-1:ℂ)^n) • (X i:SU2Poly)^n:=by
  rw [←neg_one_smul ℂ (X i:SU2Poly),smul_pow]
 simp_rw [E]
 simp only [smul_mul_assoc,mul_smul_comm,smul_smul]
 unfold totalDegree
 rw [pow_add,pow_add]
 congr 1 <;> ring
theorem actual_traceless_sign(j:Fin 3):
 toSplit 1 (rename (varPerm (Equiv.swap (0:Fin 2) 1)) (fromSplit 1 (relativeX 0 j)))= -relativeX 0 j:=by
 rw [weyl_relative]
 have H:(Equiv.swap (0:Fin 2) 1).symm (0:Fin 1).castSucc=Fin.last 1:=by decide
 rw [H,relative_last,Fin.sum_univ_one]
def SU2Grade(m:Grade):Submodule ℂ SU2Poly where
 carrier:={p| (∀e:Fin 3→₀ℕ,e≠SU2Exp m→p.coeff e=0) ∧ relSign p=p}
 zero_mem':=by
  constructor
  · intro e h;simp
  · simp
 add_mem':=by
  intro p q hp hq
  change (∀e:Fin 3→₀ℕ,e≠SU2Exp m→p.coeff e=0) ∧ relSign p=p at hp
  change (∀e:Fin 3→₀ℕ,e≠SU2Exp m→q.coeff e=0) ∧ relSign q=q at hq
  constructor
  · intro e h;rw [MvPolynomial.coeff_add,hp.1 e h,hq.1 e h,add_zero]
  · rw [map_add,hp.2,hq.2]
 smul_mem':=by
  intro r p hp
  change (∀e:Fin 3→₀ℕ,e≠SU2Exp m→p.coeff e=0) ∧ relSign p=p at hp
  constructor
  · intro e h;simp [hp.1 e h]
  · rw [map_smul,hp.2]
lemma all_mono(m:Grade)(p:SU2Grade m):p.val=(p.val.coeff (SU2Exp m)) • SU2Mono m:=by
 have E:=p.property.1
 ext e
 by_cases h:e=SU2Exp m
 · subst e;simp [SU2Mono]
 · rw [E e h];simp [SU2Mono,h]
lemma mono_nonzero(m:Grade):SU2Mono m≠0:=by simp [SU2Mono,monomial_eq_zero]
lemma even_mono(m:Grade)(h:Even (totalDegree m)):SU2Mono m∈SU2Grade m:=by
 constructor
 · intro e H;simp [SU2Mono,H]
 · rw [sign_mono,h.neg_one_pow,one_smul]
lemma odd_zero(m:Grade)(h:Odd (totalDegree m))(p:SU2Grade m):p=0:=by
 have E:=p.property.2
 nth_rw 1 [all_mono m p] at E
 rw [map_smul,sign_mono,h.neg_one_pow,neg_one_smul,smul_neg,←all_mono m p] at E
 apply Subtype.ext
 have H:(2:ℂ) • p.val=0:=by
  rw [two_smul]
  calc
   _= -p.val+p.val:=congrArg (fun z:SU2Poly=>z+p.val) E.symm
   _=0:=neg_add_cancel _
 exact (smul_eq_zero.mp H).resolve_left (by norm_num)
def even_equiv(m:Grade)(h:Even (totalDegree m)):ℂ≃ₗ[ℂ]SU2Grade m where
 toFun c:=c • ⟨SU2Mono m,even_mono m h⟩
 invFun p:=p.val.coeff (SU2Exp m)
 left_inv c:=by change (c • SU2Mono m).coeff _=c;simp [SU2Mono]
 right_inv p:=Subtype.ext (all_mono m p).symm
 map_add' c d:=by
  apply Subtype.ext
  change (c+d) • SU2Mono m=c • SU2Mono m+d • SU2Mono m
  exact add_smul c d (SU2Mono m)
 map_smul' c d:=by
  apply Subtype.ext
  change (c*d) • SU2Mono m=c • (d • SU2Mono m)
  exact mul_smul c d (SU2Mono m)
theorem SU2_even_dimension(m:Grade)(h:Even (totalDegree m)):Module.finrank ℂ (SU2Grade m)=1:=by
 rw [←LinearEquiv.finrank_eq (even_equiv m h)];simp
theorem SU2_odd_dimension(m:Grade)(h:Odd (totalDegree m)):Module.finrank ℂ (SU2Grade m)=0:=by
 letI:Subsingleton (SU2Grade m):=⟨fun p q=>by rw [odd_zero m h p,odd_zero m h q]⟩
 exact Module.finrank_zero_of_subsingleton
#print axioms actual_traceless_sign
#print axioms SU2_even_dimension
#print axioms SU2_odd_dimension
end AdS5CFT4.SUSY.MultiSym
