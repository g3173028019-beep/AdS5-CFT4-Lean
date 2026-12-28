import AdS5CFT4.Moduli.TorusCenterCP

/-! Verify that the explicit arithmetic center counterterm is well-defined
under a common integer line-bundle lift shift, and the CP map used
above is the actual reflection of the original connection followed
by transpose charge conjugation. -/
noncomputable section
namespace AdS5CFT4.Moduli.TorusCenter
open Matrix Finset
open scoped BigOperators

def reflect (x:X):X:=Function.update x 3 (-x 3)
def reflectSign (i:Fin 4):ℝ:=if i=3 then -1 else 1

theorem actual_CP_connection {N:ℕ}(u v:Charges N)(x:X)(μ:Fin 4):
    -(reflectSign μ • (A u v (reflect x) μ).transpose)=A (-u) v x μ:=by
  fin_cases μ <;> ext a b <;> by_cases h:a=b <;>
    simp [A,reflect,reflectSign,diagCharge,Matrix.transpose_apply,
      Matrix.neg_apply,Matrix.smul_apply,Complex.real_smul,h,eq_comm]

theorem centered_neg {N:ℕ}(u:Charges N):centered (-u)= -(centered u):=by
  funext a
  unfold centered mean
  simp [Pi.neg_apply,sum_neg_distrib]
  ring

theorem integer_neg {N:ℕ}(m:Fin N→ℤ):integerCharges (-m)= -(integerCharges m):=by
  funext a
  simp [integerCharges]

theorem actual_centered_CP {N:ℕ}(m n:Fin N→ℤ)(x:X)(μ:Fin 4):
    -(reflectSign μ • (A (centered (integerCharges m)) (centered (integerCharges n))
      (reflect x) μ).transpose)=A (centered (integerCharges (-m))) (centered (integerCharges n)) x μ:=by
  rw [actual_CP_connection,integer_neg,centered_neg]

theorem total_lift {N:ℕ}(m:Fin N→ℤ)(c:ℤ):
    total (fun a=>m a+c)=total m+(N:ℤ)*c:=by
  simp [total,sum_add_distrib]

theorem counterterm_lift_invariant {N:ℕ}(hp:0<N)(p:ℤ)(m n:Fin N→ℤ)(c d:ℤ):
    counterterm p (fun a=>m a+c) (fun a=>n a+d)=counterterm p m n:=by
  unfold counterterm
  rw [total_lift,total_lift]
  push_cast
  have E:(p:ℝ)*((total m:ℝ)+(N:ℝ)*(c:ℝ))*((total n:ℝ)+(N:ℝ)*(d:ℝ))/(N:ℝ)=
      (p:ℝ)*(total m:ℝ)*(total n:ℝ)/(N:ℝ)+
      ((p*(c*total n+d*total m+(N:ℤ)*c*d):ℤ):ℝ):=by
    push_cast
    field_simp [show (N:ℝ)≠0 by exact_mod_cast hp.ne'] <;>ring
  rw [E,phase_add_charge,phase_integer,mul_one]

theorem counterterm_period {N:ℕ}(hp:0<N)(p:ℤ)(m n:Fin N→ℤ):
    counterterm (p+(N:ℤ)) m n=counterterm p m n:=by
  unfold counterterm
  push_cast
  have E:((p:ℝ)+(N:ℝ))*(total m:ℝ)*(total n:ℝ)/(N:ℝ)=
    (p:ℝ)*(total m:ℝ)*(total n:ℝ)/(N:ℝ)+((total m*total n:ℤ):ℝ):=by
    push_cast
    field_simp [show (N:ℝ)≠0 by exact_mod_cast hp.ne'] <;>ring
  rw [E,phase_add_charge,phase_integer,mul_one]

theorem actual_fractional_saddle(N:ℕ)(g:ℝ)(x:X):
    F (centered (integerCharges (unitFlux N))) (centered (integerCharges (unitFlux N))) x 0 1=
      F (centered (integerCharges (unitFlux N))) (centered (integerCharges (unitFlux N))) x 2 3 ∧
    YMAction g (centered (integerCharges (unitFlux N))) (centered (integerCharges (unitFlux N)))=
      4*Real.pi^2/g^2*(1-1/((N:ℝ)+1)):=by
  obtain ⟨h,_,Q⟩:=selected_selfdual g (centered (integerCharges (unitFlux N))) x
  refine ⟨h,?_⟩
  rw [Q,←nonintegerNumber,unit_fractional]

#print axioms actual_centered_CP
#print axioms counterterm_lift_invariant
#print axioms counterterm_period
#print axioms actual_fractional_saddle
end AdS5CFT4.Moduli.TorusCenter
