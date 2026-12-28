import AdS5CFT4.Perturbative.CuspLadderVolterra

/-! Genuine ordered finite rectangle diagram bounds.
There are n! orderings on each of the two lines, giving
a square factorial suppression, not just a formal
geometric power count. Prove it by actual integration. -/
noncomputable section
namespace AdS5CFT4.Perturbative.CuspLadder
open Real MeasureTheory Set intervalIntegral
open scoped BigOperators Nat

def bound(M:ℝ)(n:ℕ)(T S:ℝ):ℝ:=
  M^n/(n.factorial:ℝ)^2*T^n*S^n

theorem bound_nonneg {M T S:ℝ}(m:0≤M)(t:0≤T)(s:0≤S)(n:ℕ):
    0≤bound M n T S:=by unfold bound; positivity

theorem power_integral(n:ℕ)(T D:ℝ):
    ∫t in (0:ℝ)..T,D*t^n=D*T^(n+1)/(n+1):=by
  rw [intervalIntegral.integral_const_mul,integral_pow]
  simp only [pow_zero,zero_pow (Nat.succ_ne_zero n),sub_zero]
  ring

theorem rung_majorant {P:ℝ×ℝ→ℝ}(A:Continuous P){M:ℝ}(m:0≤M)
    (H:∀z,0≤P z ∧ P z≤M)(n:ℕ)(T S:ℝ)(t:0≤T)(s:0≤S):
    0≤ladder P n (T,S) ∧ ladder P n (T,S)≤bound M n T S:=by
  induction n generalizing T S with
  | zero=>simp [ladder,bound]
  | succ n ih=>
    rw [ladder]
    constructor
    · unfold step
      apply intervalIntegral.integral_nonneg t
      intro u U
      apply intervalIntegral.integral_nonneg s
      intro v V
      exact mul_nonneg (H _).1 (ih u v U.1 V.1).1
    · let D:=M^(n+1)/(n.factorial:ℝ)^2
      have dn:0≤D:=by unfold D; positivity
      have E:∀u∈Icc (0:ℝ) T, (∫v in (0:ℝ)..S,P (u,v)*ladder P n (u,v))≤
        D*u^n*S^(n+1)/(n+1):=by
        intro u U
        calc
          _≤∫v in (0:ℝ)..S,(D*u^n)*v^n:=by
            apply intervalIntegral.integral_mono_on s
            · exact ((A.mul (ladder_cont A n)).comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
            · exact (continuous_const.mul (continuous_id.pow _)).intervalIntegrable _ _
            · intro v V
              have J:=ih u v U.1 V.1
              have L:=mul_le_mul (H (u,v)).2 J.2 J.1 m
              have R:M*bound M n u v=(D*u^n)*v^n:=by
                unfold bound D;rw [pow_succ];ring
              exact L.trans_eq R
          _=_:=power_integral n S (D*u^n)
      unfold step
      calc
        _≤∫u in (0:ℝ)..T,(D*S^(n+1)/(n+1))*u^n:=by
          apply intervalIntegral.integral_mono_on t
          · have C : Continuous (fun u:ℝ=>∫v in (0:ℝ)..S,P (u,v)*ladder P n (u,v)) := by
              apply continuous_parametric_intervalIntegral_of_continuous' (a₀:=0) (b₀:=S)
              exact A.mul (ladder_cont A n)
            exact C.intervalIntegrable _ _
          · exact (continuous_const.mul (continuous_id.pow _)).intervalIntegrable _ _
          · intro u U
            exact (E u U).trans_eq (by ring)
        _=bound M (n+1) T S:=by
          rw [power_integral];unfold bound D
          rw [Nat.factorial_succ]
          push_cast
          have N:(n:ℝ)+1≠0:=by positivity
          have F:(n.factorial:ℝ)≠0:=by exact_mod_cast Nat.factorial_ne_zero n
          field_simp [N,F] <;>ring

theorem bound_summable {M T S:ℝ}(m:0≤M)(t:0≤T)(s:0≤S):
    Summable (fun n=>bound M n T S):=by
  have H:=Real.summable_pow_div_factorial (M*T*S)
  apply H.of_nonneg_of_le (fun n=>bound_nonneg m t s n)
  intro n
  unfold bound
  have F:1≤(n.factorial:ℝ):=by exact_mod_cast Nat.factorial_pos n
  have D:0<(n.factorial:ℝ):=by positivity
  rw [mul_pow,mul_pow]
  calc _=(M^n*T^n*S^n)/(n.factorial:ℝ)^2:=by ring
       _≤(M^n*T^n*S^n)/(n.factorial:ℝ):=
         div_le_div_of_nonneg_left (by positivity) D (by nlinarith)
  
theorem packet_summable {P:ℝ×ℝ→ℝ}(A:Continuous P){M:ℝ}(m:0≤M)
    (H:∀z,0≤P z ∧ P z≤M)(T S:ℝ)(t:0≤T)(s:0≤S):
    Summable (fun n=>ladder P n (T,S)):=
  (bound_summable m t s).of_nonneg_of_le
    (fun n=>(rung_majorant A m H n T S t s).1)
    (fun n=>(rung_majorant A m H n T S t s).2)

#print axioms rung_majorant
#print axioms packet_summable
end AdS5CFT4.Perturbative.CuspLadder
