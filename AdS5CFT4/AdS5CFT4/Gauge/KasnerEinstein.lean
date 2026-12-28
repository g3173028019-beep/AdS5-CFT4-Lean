import AdS5CFT4.Gauge.KasnerDiagFull
/-! Actual full Ricci contraction and vacuum Einstein condition on
the two physical Kasner constraints. The radial Weyl warping is
not required to vanish; no spacetime equation of motion is assumed. -/
noncomputable section
namespace AdS5CFT4.Gauge.Kasner
open Real Finset
open scoped BigOperators
def Condition(p:Fin 3→ℝ):Prop:=(∑i,p i)=1 ∧ (∑i,p i^2)=1
theorem sign_sq(a:I):sign a^2=1:=by cases a <;>simp [sign];rename_i a;cases a <;>norm_num [sign]
def ric(q ρ:ℝ)(Ps:Fin 3→ℝ)(a b:I):ℝ:=∑c:I,sign c*lowered q ρ Ps c a c b
theorem ric_diagonal(q ρ:ℝ)(Ps:Fin 3→ℝ)(a b:I):
    ric q ρ Ps a b=(if a=b then sign a*(∑c:I,sectional q ρ Ps c a) else 0):=by
  unfold ric
  simp_rw [actual_full_curvature]
  by_cases h:a=b
  · subst b
    rw [if_pos rfl,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro c _
    by_cases e:c=a
    · subst c;simp [diagCurv,sectional]
    · have A:sign c*sign c=1:=by rw [←pow_two,sign_sq]
      simp [diagCurv,e,Ne.symm e]
      calc
        _=(sign c*sign c)*sign a*sectional q ρ Ps c a:=by ring
        _=_:=by rw [A,one_mul]
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro c _
    have H:¬(c=b∧a=c):=by rintro ⟨H,E⟩;exact h (E.trans H)
    simp [diagCurv,h,Ne.symm h,H]
theorem section_sum {p:Fin 3→ℝ}(h:Condition p)(q ρ:ℝ)(a:I):
    (∑c:I,sectional q ρ (fun i=>p i*ρ) c a)= -4*q^2:=by
  have H₁:=h.1
  have H₂:=h.2
  cases a with
  | none=>norm_num [Fintype.sum_option,Fin.sum_univ_three,sectional,extra]
          <;>ring
  | some a=>
    cases a with
    | none=>
      norm_num [Fintype.sum_option,Fin.sum_univ_three,sectional,extra] at H₁ H₂ ⊢
      linear_combination ρ^2*(H₂-H₁)
    | some i=>
      fin_cases i <;>
        norm_num [Fintype.sum_option,Fin.sum_univ_three,sectional,extra] at H₁ ⊢
      all_goals try (linear_combination p 0*ρ^2*H₁)
      all_goals try (linear_combination p 1*ρ^2*H₁)
      all_goals linear_combination p 2*ρ^2*H₁
theorem vacuum_ricci {p:Fin 3→ℝ}(h:Condition p)(q ρ:ℝ)(a b:I):
    ric q ρ (fun i=>p i*ρ) a b=(if a=b then -4*q^2*sign a else 0):=by
  rw [ric_diagonal,section_sum h]
  split_ifs <;>ring
theorem original_vacuum_AdS5 {L t z:ℝ}(lp:0<L)(tp:0<t)(zp:0<z){p:Fin 3→ℝ}(h:Condition p)(a b:I):
    (∑c:I,sign c*physicalCurv L p t z c a c b)=
      (if a=b then -4/L^2*sign a else 0):=by
  simp_rw [original_curvature lp tp zp]
  change ric (q L) (rho L t z) (P L p t z) a b=_
  unfold P
  rw [vacuum_ricci h]
  unfold q
  split_ifs <;>ring
#print axioms original_vacuum_AdS5
end AdS5CFT4.Gauge.Kasner
