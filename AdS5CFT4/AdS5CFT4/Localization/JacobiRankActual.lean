import AdS5CFT4.Localization.JacobiRankMeasured
import AdS5CFT4.Localization.JacobiRankVanishing
/-! # Exact all-rank finite Jacobi radial differential recurrence, N≥4
The verified Euler total-derivative certificate for the actual
finite coefficient gives the original rational B_N recurrence
away from its removable t=1 chart point. No generating-function
jet or all-rank perturbative equality is assumed.
-/
noncomputable section
open Real Polynomial
namespace AdS5CFT4.Localization.JacobiRank

def cP(m:ℕ)(t:ℝ):ℝ:=((P t)^(m+3)*V (m+5:ℝ) t).coeff (m+5)
def cM(m:ℕ)(t:ℝ):ℝ:=((P t)^(m+1)*V (m+3:ℝ) t).coeff (m+3)

theorem residue_coeff(m:ℕ)(t:ℝ):
    ((P t)^m*resid (m+4:ℝ) t).coeff (m+5)=
    (m+4:ℝ)*(m+3)*(t-1)^2*cP m t-2*((m+4:ℝ)^2-1)*q t*c0 m t+
      (m+4:ℝ)*(m+5)*q t*(t+1)^2*cM m t-
       (q t*t^2*c2 m t+R1 (m+4:ℝ) t*c1 m t+R0 (m+4:ℝ) t*c0 m t):=by
  have E:(P t)^m*resid (m+4:ℝ) t=
      C ((m+4:ℝ)*(m+3)*(t-1)^2)*((P t)^(m+3)*V (m+5:ℝ) t)-
      C (2*((m+4:ℝ)^2-1)*q t)*X*numeratorF m t+
      C ((m+4:ℝ)*(m+5)*q t*(t+1)^2)*X^2*((P t)^(m+1)*V (m+3:ℝ) t)-
      X*(C (q t*t^2)*numeratorF2 m t+C (R1 (m+4:ℝ) t)*numeratorF1 m t+C (R0 (m+4:ℝ) t)*numeratorF m t):=by
    unfold resid numeratorF numeratorF1 numeratorF2
    rw [show (m+4:ℝ)-1=m+3 by ring,show (m+4:ℝ)+1=m+5 by ring]
    simp only [pow_add,pow_one]
    ring
  rw [E]
  have S(p:ℝ[X]):(X*p).coeff (m+5)=p.coeff (m+4):=by simpa using coeff_X_mul p (m+4)
  have S2(p:ℝ[X]):(X^2*p).coeff (m+5)=p.coeff (m+3):=by
    rw [show m+5=(m+3)+2 by omega,coeff_X_pow_mul]
  rw [show C (2*((m+4:ℝ)^2-1)*q t)*X*numeratorF m t=
    C (2*((m+4:ℝ)^2-1)*q t)*(X*numeratorF m t) by ring,
    show C ((m+4:ℝ)*(m+5)*q t*(t+1)^2)*X^2*((P t)^(m+1)*V (m+3:ℝ) t)=
      C ((m+4:ℝ)*(m+5)*q t*(t+1)^2)*(X^2*((P t)^(m+1)*V (m+3:ℝ) t)) by ring]
  simp only [coeff_add,coeff_sub,coeff_C_mul,S,S2,cP,cM,c0,c1,c2]

theorem cP_shape(m:ℕ){t:ℝ}(T:t≠1):jacB (m+5) t=normInv (m+5) t*cP m t:=by
  rw [B_shape _ (by omega) T,cP,show m+5-2=m+3 by omega]
  push_cast
  rfl
theorem cM_shape(m:ℕ){t:ℝ}(T:t≠1):jacB (m+3) t=normInv (m+3) t*cM m t:=by
  rw [B_shape _ (by omega) T,cM,show m+3-2=m+1 by omega]
  push_cast
  rfl

theorem jacobi_rank_actual(m:ℕ){t:ℝ}(T:0<t)(H:t≠1):
    t^2*deriv (deriv (jacB (m+4))) t+2*t*deriv (jacB (m+4)) t=
      (m+4:ℝ)*(m+3)*jacB (m+5) t-2*((m+4:ℝ)^2-1)*jacB (m+4) t+
      (m+4:ℝ)*(m+5)*jacB (m+3) t:=by
  rw [B_L m T H,cP_shape m H,B0_eq m H,cM_shape m H,norm_plus (m+4) T,norm_minus (m+3) T]
  have E:=residual_zero m t
  rw [residue_coeff] at E
  have D:=delta_scaled (m+4) T H
  have D2:=delta2_scaled (m+4) T H
  push_cast at D D2
  unfold R1 R0 at E
  have U:q t≠0:=by unfold q; exact mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr H)) (pow_ne_zero _ (by positivity))
  have W:q t/(t+1)^2=(t-1)^2:=by unfold q;field_simp [show t+1≠0 by positivity]
  -- exact common denominator coefficient identity, with actual first/second delta scalings
  apply (mul_right_cancel₀ U) -- common nonzero scalar factor q(t)
  linear_combination (norm:=ring_nf) -normInv (m+4) t*E+
    (-2*t^2*c1 m t-2*t*c0 m t)*normInv (m+4) t*D+
    t^2*c0 m t*normInv (m+4) t*D2-(m+4:ℝ)*(m+3)*cP m t*normInv (m+4) t*W

#print axioms residue_coeff
#print axioms jacobi_rank_actual
end AdS5CFT4.Localization.JacobiRank
