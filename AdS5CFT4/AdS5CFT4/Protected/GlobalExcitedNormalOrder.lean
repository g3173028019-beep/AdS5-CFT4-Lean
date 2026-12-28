import AdS5CFT4.Protected.GlobalExcitedFockStates
/-! The original normal-ordered 16-word quartic on the actual
two-particle finite-mode states reduces to precisely six copies
of the pair-annihilator Gram. This is a measured operator
identity on the selected states, not an imposed truncation to the
two-creator terms. -/
noncomputable section
namespace AdS5CFT4.Protected.GlobalQuartic.Excited
open Complex MvPolynomial Finset
open AdS5CFT4.Perturbative.BargmannTransport (inner_conj inner_sum_right)
open scoped Classical ComplexConjugate

def normalWord6(v:I6→ℝ)(k:ℕ)(F:P6):P6:=(upper v)^[k] ((lower v)^[4-k] F)
def normalFourth6(v:I6→ℝ)(F:P6):P6:=∑w:Fin 4→Bool,normalWord6 v (creators w) F

lemma inner_zero_left6(F:P6):Gaussian.inner (0:P6) F=0:=by simp [Gaussian.inner_coeff]
lemma inner_zero_right6(F:P6):Gaussian.inner F (0:P6)=0:=by simp [Gaussian.inner_coeff]
lemma lower_zero6(v:I6→ℝ):lower v 0=0:=by simp [lower]

lemma iter_upper_adjoint(v:I6→ℝ)(k:ℕ)(F G:P6):
 Gaussian.inner F ((upper v)^[k] G)=Gaussian.inner ((lower v)^[k] F) G:=by
 induction k generalizing F G with
 | zero=>rfl
 | succ k ih=>
   rw [Function.iterate_succ_apply',←inner_conj,actual_upper_adjoint,inner_conj,ih]
   rw [Function.iterate_succ_apply]

lemma third_annihilation(v:I6→ℝ)(F:P6)(h:∃a:ℂ,pairLower v F=C a):
 (lower v)^[3] F=0:=by
 obtain ⟨a,H⟩:=h
 rw [show (3:ℕ)=2+1 by decide,Function.iterate_succ_apply',show (lower v)^[2] F=pairLower v F by rfl,H,lower_C]

lemma higher_annihilation(v:I6→ℝ)(F:P6)(h:∃a:ℂ,pairLower v F=C a){k:ℕ}(hk:3≤k):
 (lower v)^[k] F=0:=by
 rw [show k=(k-3)+3 by omega,Function.iterate_add_apply,third_annihilation v F h]
 induction (k-3) with
 | zero=>rfl
 | succ n ih=>rw [Function.iterate_succ_apply',ih,lower_zero6]

lemma two_creator_read(v:I6→ℝ)(F G:P6)(hf:∃a:ℂ,pairLower v F=C a)(hg:∃a:ℂ,pairLower v G=C a)
 {k:ℕ}(hk:k≤4):
 Gaussian.inner F (normalWord6 v k G)=if k=2 then Gaussian.inner (pairLower v F) (pairLower v G) else 0:=by
 unfold normalWord6
 rw [iter_upper_adjoint]
 by_cases E:k=2
 · subst k;rfl
 · rw [if_neg E]
   by_cases H:3≤k
   · rw [higher_annihilation v F hf H,inner_zero_left6]
   · have H':3≤4-k:=by omega
     rw [higher_annihilation v G hg H',inner_zero_right6]

theorem actual_normalFourth6(v:I6→ℝ)(F G:P6)(hf:∃a:ℂ,pairLower v F=C a)(hg:∃a:ℂ,pairLower v G=C a):
 Gaussian.inner F (normalFourth6 v G)=6*Gaussian.inner (pairLower v F) (pairLower v G):=by
 rw [normalFourth6,inner_sum_right]
 have E(w:Fin 4→Bool):Gaussian.inner F (normalWord6 v (creators w) G)=
    if creators w=2 then Gaussian.inner (pairLower v F) (pairLower v G) else 0:=
  two_creator_read v F G hf hg (creators_le w)
 simp_rw [E]
 rw [←Finset.sum_filter,Finset.sum_const]
 have J:=creation_count (2:Fin 5)
 norm_num at J
 rw [J,nsmul_eq_mul,show Nat.choose 4 2=6 by decide]
 norm_num

#print axioms iter_upper_adjoint
#print axioms actual_normalFourth6
end AdS5CFT4.Protected.GlobalQuartic.Excited
