import AdS5CFT4.Localization.TTStarLaguerreTower
/-! # Exact three-term recurrence of the already measured monic tower
Derive the lowering relation from the actual Rodrigues recurrence.
No new normalization or externally assigned recurrence coefficients.
These coefficients govern the quartic angular insertion's second
radial moment for every tower depth.
-/
noncomputable section
open Real Polynomial
namespace AdS5CFT4.Localization.MassLocal
open TTStarLaguerreTower

theorem laguerre_lower(a:ℝ)(n:ℕ):
    X*(P a (n+1)).derivative=C ((n:ℝ)+1)*P a (n+1)+C (((n:ℝ)+1)*(a+n))*P a n:=by
  induction n with
  | zero =>
    simp [P]
  | succ n ih=>
    let A:=P a (n+1)
    let B:=P a n
    let b:ℝ:=((n:ℝ)+1)*(a+n)
    have H:X*A.derivative=C ((n:ℝ)+1)*A+C b*B:=ih
    have D:=congrArg Polynomial.derivative H
    simp only [derivative_mul,derivative_add,derivative_X,derivative_C,one_mul,zero_mul,zero_add] at D
    have DD:X^2*A.derivative.derivative=C (n:ℝ)*(X*A.derivative)+C b*(X*B.derivative):=by
      simp only [map_add,map_one] at D
      linear_combination X*D
    have R:X*B.derivative=X*B-C (a+n)*B-A:=by
      change X*(P a n).derivative=X*P a n-C (a+n)*P a n-P a (n+1)
      rw [P]
      ring
    have Next:P a (n+1+1)=X*A-C (a+((n:ℕ)+1:ℕ))*A-X*A.derivative:=rfl
    change X*(P a (n+1+1)).derivative=C (((n+1:ℕ):ℝ)+1)*P a (n+1+1)+
      C ((((n+1:ℕ):ℝ)+1)*(a+((n+1:ℕ):ℝ)))*A
    rw [Next]
    simp only [derivative_sub,derivative_mul,derivative_X,derivative_C,one_mul,zero_mul,zero_add]
    have E:X*(A+X*A.derivative-C (a+((n:ℕ)+1:ℕ))*A.derivative-
        (A.derivative+X*A.derivative.derivative))=
      X*A+X*(X*A.derivative)-C (a+((n:ℕ)+1:ℕ))*(X*A.derivative)-X*A.derivative-X^2*A.derivative.derivative:=by ring
    rw [E,DD,R,H]
    push_cast
    unfold b
    simp only [map_add,map_mul,map_one,map_ofNat]
    ring

theorem laguerre_three_zero(a:ℝ):X*P a 0=P a 1+C a*P a 0:=by simp [P]

theorem laguerre_three(a:ℝ)(n:ℕ):
    X*P a (n+1)=P a (n+2)+C (a+2*(n+1:ℕ))*P a (n+1)+C (((n:ℝ)+1)*(a+n))*P a n:=by
  rw [show P a (n+2)=X*P a (n+1)-C (a+(n+1:ℕ))*P a (n+1)-X*(P a (n+1)).derivative from rfl,
    laguerre_lower a n]
  push_cast
  simp only [map_add,map_mul,map_one,map_ofNat]
  ring

#print axioms laguerre_lower
#print axioms laguerre_three
end AdS5CFT4.Localization.MassLocal
