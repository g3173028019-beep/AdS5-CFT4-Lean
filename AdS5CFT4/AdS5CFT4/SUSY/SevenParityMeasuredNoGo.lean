import AdS5CFT4.SUSY.SevenParityChargeNoGo

/-! # No-go expressed on actual projected trace polynomials

Transfer the obstruction through the independently measured
faithful physical state map, not a guessed coefficient metric.
The finite-N hypotheses are now equality of actual operators.
-/
noncomputable section
namespace AdS5CFT4.SUSY.SevenParity
open AdS5CFT4.Perturbative Matrix MvPolynomial
open AdS5CFT4.SUSY.SL2Finite (Poly)

lemma state_sub (N:ℕ)(v w:Coeff) :
    state N (v-w)=state N v-state N w := by
  unfold state rawState
  simp only [Pi.sub_apply,map_sub,map_mul,map_add,SixImpurity.suEval_C]
  ring

lemma state_scale (N:ℕ)(a:ℂ)(v:Coeff) :
    state N (a • v)=a • state N v := by
  unfold state rawState
  simp only [Pi.smul_apply,smul_eq_mul,map_mul,map_add,SixImpurity.suEval_C,
    MvPolynomial.smul_eq_C_mul]
  ring

theorem state_faithful {N:ℕ}(h:4≤N) : Function.Injective (state N) := by
  intro v w E
  have Z:state N (v-w)=0:=by rw [state_sub,E,sub_self]
  exact sub_eq_zero.mp (actual_state_injective h _ Z)

theorem no_measured_even_partner {N:ℕ}(h:4≤N)(v:Coeff)
    (p:state N (parity v)=state N v)
    (e:SixImpurity.suEval N (oneLoop (rawState v))=(5*(N:ℂ)) • state N v) :
    v=0 := by
  apply no_even_at_odd_energy (N:ℂ)
  · exact state_faithful h p
  · apply state_faithful h
    rw [state_scale,←physical_H N (by omega)]
    exact e

/-- A rank-family of true operators acting within the active block
cannot continuously extend the literal planar odd generator. -/
theorem measured_no_continuous_charge (Q:ℝ→Charge)
    (H:∀ N:ℕ,4≤N→∀v:Coeff,
      state N (Q ((N:ℝ)⁻¹) (matrixH (N:ℂ)*ᵥ v)) =
        SixImpurity.suEval N (oneLoop (rawState (Q ((N:ℝ)⁻¹) v))))
    (P:∀ N:ℕ,4≤N→∀v:Coeff,
      state N (Q ((N:ℝ)⁻¹) (parity v))=
        state N (-(parity (Q ((N:ℝ)⁻¹) v))))
    (ct:ContinuousAt (fun t:ℝ=>Q t oddVec) 0):
    ∀ N:ℕ,4≤N→
      state N (Q 0 oddVec)≠
        SixImpurity.suEval N (planarChargeWord b7-planarChargeWord c7) := by
  have H' (N:ℕ)(h:4≤N):conserves (N:ℂ) (Q ((N:ℝ)⁻¹)) := by
    intro v
    apply state_faithful h
    rw [←physical_H N (by omega)]
    exact H N h v
  have P' (N:ℕ)(h:4≤N):parityOdd (Q ((N:ℝ)⁻¹)):=by
    intro v
    exact state_faithful h (P N h v)
  intro N h E
  rw [actual_planar_read N] at E
  exact no_continuous_planar_charge Q H' P' ct (state_faithful h E)

#print axioms no_measured_even_partner
#print axioms measured_no_continuous_charge
end AdS5CFT4.SUSY.SevenParity
