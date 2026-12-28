import AdS5CFT4.SUSY.SingletonGramAdjoint
import AdS5CFT4.SUSY.SingletonPhysicalLetters
/-! Independent physical Bargmann norm of actual positive
helicity field-strength letters. F_{11} has (a0)^2,
and its n divided spacetime derivatives have occupations
a0=n+2, b0=n. Compared to the base F norm 2, their weight
is (n+1)(n+2)/2, not the scalar derivative weight 1. -/
noncomputable section
open BigOperators
namespace AdS5CFT4.SUSY.GluonCollinear
open Singleton
set_option backward.isDefEq.respectTransparency false
def fOcc(n:ℕ):BI→₀ℕ:=Finsupp.single (.inl (0:Fin 2)) (n+2)+Finsupp.single (.inr (0:Fin 2)) n
def fLabel(n:ℕ):Occupation:=(fOcc n,∅)
lemma f_a(n:ℕ)(i:Fin 2):fOcc n (.inl i)=if i=0 then n+2 else 0:=by fin_cases i<;>simp [fOcc,Finsupp.add_apply,Finsupp.single_apply]
lemma f_b(n:ℕ)(i:Fin 2):fOcc n (.inr i)=if i=0 then n else 0:=by fin_cases i<;>simp [fOcc,Finsupp.add_apply,Finsupp.single_apply]
lemma f_na(n:ℕ):na (fOcc n)=n+2:=by simp [na,f_a]
lemma f_nb(n:ℕ):nb (fOcc n)=n:=by simp [nb,f_b]
lemma f_physical(n:ℕ):physical (basis (fLabel n)):=by
 have H:charge (fOcc n) ∅=0:=(charge_zero_iff _ _).2 (by simp [legal,f_na,f_nb])
 change central (basis (fOcc n,∅))=0
 rw [central_read,H,zero_smul]
lemma f_weight(n:ℕ):gramWeight (fLabel n)=((n+2).factorial:ℝ)*(n.factorial:ℝ):=by
 unfold gramWeight fLabel
 rw [Fintype.prod_sum_type]
 simp [f_a,f_b,Fin.prod_univ_two]
def fDiv(n:ℕ):Fock:= (1/(n.factorial:ℂ)) • basis (fLabel n)
def weight(n:ℕ):ℝ:=((n+1:ℝ)*(n+2))/2
theorem actual_norm(n:ℕ):(gram (fDiv n) (fDiv n)).re=2*weight n:=by
 rw [fDiv,gram_smul_left,gram_smul_right,gram_basis,if_pos rfl,f_weight]
 have H:(n.factorial:ℂ)≠0:=by exact_mod_cast Nat.factorial_ne_zero n
 have E:star (1/(n.factorial:ℂ))=(1/(n.factorial:ℂ)):=by simp
 rw [E,Nat.factorial_succ,Nat.factorial_succ]
 push_cast
 have G:((1/(n.factorial:ℂ))*(1/(n.factorial:ℂ)*
    (((n:ℂ)+2)*(((n:ℂ)+1)*(n.factorial:ℂ))*(n.factorial:ℂ))))=((n:ℂ)+1)*((n:ℂ)+2):=by field_simp [H] <;> ring
 -- Actual conjugate product is real and positive, before taking its real part.
 push_cast at G
 rw [show (n:ℂ)+1+1=(n:ℂ)+2 by ring]
 rw [G]
 simp [weight,Complex.mul_re,Complex.add_re]
 ring
#print axioms f_physical
#print axioms f_weight
#print axioms actual_norm
end AdS5CFT4.SUSY.GluonCollinear
