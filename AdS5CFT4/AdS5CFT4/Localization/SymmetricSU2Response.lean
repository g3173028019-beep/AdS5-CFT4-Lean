import AdS5CFT4.Localization.SymmetricSU2
/-! # Exact weak-coupling SU(2) symmetric Wilson coefficient
The actual finite-rank character from every occupation has an
analytic λ-extension. Differentiate its finite sum at zero and
evaluate the true sum of squared weights. The result is the
symmetric-spin quadratic Casimir coefficient, with the complete
(k+1)-dimensional trace, not an arbitrary winding prescription.
-/
open Real Finset Set
noncomputable section
namespace AdS5CFT4.Localization.SymmetricSU2Response
open SymmetricCharacter SymmetricSU2

theorem linear_sum(n:ℕ):(∑j∈range (n+1),(j:ℝ))=(n:ℝ)*(n+1)/2:=by
  induction n with
  | zero=>norm_num
  | succ n ih=>
    rw [show n.succ+1=n+1+1 by rfl,sum_range_succ,ih]
    push_cast
    ring

theorem square_sum(n:ℕ):(∑j∈range (n+1),(j:ℝ)^2)=(n:ℝ)*(n+1)*(2*n+1)/6:=by
  induction n with
  | zero=>norm_num
  | succ n ih=>
    rw [show n.succ+1=n+1+1 by rfl,sum_range_succ,ih]
    push_cast
    ring

theorem weight_sq_sum(k:ℕ):
    (∑j:Fin (k+1),(weight k j)^2)=(k+1:ℝ)*k*(k+2)/3:=by
  unfold weight
  rw [Fin.sum_univ_eq_sum_range (fun j:ℕ ↦(2*(j:ℝ)-k)^2)]
  simp_rw [show ∀j:ℕ,(2*(j:ℝ)-k)^2=4*(j:ℝ)^2-(4*(k:ℝ))*(j:ℝ)+(k:ℝ)^2 by intro j;ring]
  rw [sum_add_distrib,sum_sub_distrib,←mul_sum,←mul_sum,square_sum,linear_sum,sum_const,card_range,nsmul_eq_mul]
  push_cast
  ring

def term(m lam:ℝ):ℝ:=exp (m^2*lam/32)*(1+m^2*lam/16)
def analyticLoop(k:ℕ)(lam:ℝ):ℝ:=(∑j:Fin (k+1),term (weight k j) lam)/(k+1:ℕ)
def physicalLoop(k:ℕ)(lam:ℝ):ℝ:=wilsonSym 2 k (sqrt lam/(2*sqrt 2))
theorem actual_eq(k:ℕ){lam:ℝ}(L:0≤lam):physicalLoop k lam=analyticLoop k lam:=by
  unfold physicalLoop analyticLoop
  rw [exact_closed]
  apply congrArg (fun x:ℝ ↦x/((k+1:ℕ):ℝ))
  apply sum_congr rfl
  intro j _
  have E:(weight k j*(sqrt lam/(2*sqrt 2)))^2=(weight k j)^2*lam/8:=by
    rw [mul_pow,div_pow,mul_pow,sq_sqrt (by norm_num : (0:ℝ)≤2),sq_sqrt L]
    ring
  rw [E]
  unfold term
  rw [show (weight k j)^2*lam/8/4=(weight k j)^2*lam/32 by ring,
    show (weight k j)^2*lam/8/2=(weight k j)^2*lam/16 by ring]

theorem term_zero(m:ℝ):term m 0=1:=by simp [term]
theorem term_D(m:ℝ):HasDerivAt (term m) (3*m^2/32) 0:=by
  have A:HasDerivAt (fun x:ℝ ↦m^2*x/32) (m^2/32) 0:=by
    simpa using ((hasDerivAt_id' (0:ℝ)).const_mul (m^2)).div_const 32
  have B:HasDerivAt (fun x:ℝ ↦1+m^2*x/16) (m^2/16) 0:=by
    simpa using (((hasDerivAt_id' (0:ℝ)).const_mul (m^2)).div_const 16).const_add 1
  have H:=A.exp.mul B
  apply H.congr_deriv
  simp
  ring

theorem analytic_zero(k:ℕ):analyticLoop k 0=1:=by
  unfold analyticLoop
  simp only [term_zero,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  exact div_self (by positivity)

theorem analytic_D(k:ℕ):HasDerivAt (analyticLoop k) ((k:ℝ)*(k+2)/32) 0:=by
  have H:HasDerivAt (fun x ↦∑j:Fin (k+1),term (weight k j) x)
      (∑j:Fin (k+1),3*(weight k j)^2/32) 0:=
    HasDerivAt.fun_sum (fun j _ ↦term_D (weight k j))
  apply (H.div_const ((k+1:ℕ):ℝ)).congr_deriv
  rw [←sum_div,←mul_sum,weight_sq_sum]
  push_cast
  field_simp [show (k:ℝ)+1≠0 by positivity] <;>ring

theorem physical_right_D(k:ℕ):HasDerivWithinAt (physicalLoop k) ((k:ℝ)*(k+2)/32) (Ici 0) 0:=by
  apply (analytic_D k).hasDerivWithinAt.congr
  · intro lam L
    exact actual_eq k L
  · exact actual_eq k le_rfl

def quadraticCasimir(k:ℕ):ℝ:=(k:ℝ)*(k+2)/4
theorem physical_casimir(k:ℕ):
    HasDerivWithinAt (physicalLoop k) (quadraticCasimir k/8) (Ici 0) 0:=by
  apply (physical_right_D k).congr_deriv
  unfold quadraticCasimir
  ring

#print axioms actual_eq
#print axioms physical_casimir
end AdS5CFT4.Localization.SymmetricSU2Response
