import AdS5CFT4.Localization.MassRadialLaguerreRecurrence
import AdS5CFT4.Localization.TTStarHankel
/-! # All-depth exact first and second radial moments of the monic tower
The orthogonal norms come from the already measured real radial
integrals. The new multiplication recurrence produces exact moments
in every normalized excited radial state, retaining the finite shape
a=(N²−1)/2; no large-N approximation enters.
-/
noncomputable section
open Real Polynomial
namespace AdS5CFT4.Localization.MassLocal
open TTStarRadialMeasure TTStarRadialPolynomial TTStarLaguerreTower TTStarHankel

abbrev Rread{N:ℕ}(N2:1<N):ℝ[X] →ₗ[ℝ] ℝ:=read N2 (y:=1) (by norm_num)
abbrev Lp(N n:ℕ):ℝ[X]:=P (shape N) n

theorem radial_read_C{N:ℕ}(N2:1<N)(a:ℝ)(p:ℝ[X]):
    Rread N2 (C a*p)=a*Rread N2 p:=by
  rw [←Polynomial.smul_eq_C_mul,map_smul,smul_eq_mul]

theorem h_succ(a:ℝ)(n:ℕ):h a (n+1)=((n:ℝ)+1)*(a+n)*h a n:=by
  unfold h
  rw [Nat.factorial_succ,rising_succ]
  push_cast
  ring

theorem radial_read_sq{N:ℕ}(N2:1<N)(n:ℕ):Rread N2 ((Lp N n)^2)=h (shape N) n:=
  actual_norm N2 (by norm_num) n
theorem radial_read_cross{N:ℕ}(N2:1<N){n m:ℕ}(H:n≠m):Rread N2 (Lp N n*Lp N m)=0:=
  orthogonality N2 (by norm_num) H

theorem radial_state_mean{N:ℕ}(N2:1<N)(n:ℕ):
    Rread N2 (X*(Lp N n)^2)=(shape N+2*n)*h (shape N) n:=by
  cases n with
  | zero=>
    simp [Lp,P,h,rising_zero]
    simpa [pow_one,rising_succ,rising_zero] using (power_read N2 (y:=1) (by norm_num) 1)
  | succ n=>
    change Rread N2 (X*(P (shape N) (n+1))^2)=_
    rw [pow_two,←mul_assoc,laguerre_three]
    simp only [add_mul,map_add,mul_assoc,radial_read_C]
    rw [radial_read_cross N2 (show n+2≠n+1 by omega),←pow_two,radial_read_sq,
      radial_read_cross N2 (show n≠n+1 by omega)]
    simp

theorem radial_state_second{N:ℕ}(N2:1<N)(n:ℕ):
    Rread N2 (X^2*(Lp N n)^2)=
      ((shape N)^2+shape N+6*(shape N)*n+6*(n:ℝ)^2)*h (shape N) n:=by
  cases n with
  | zero=>
    simp [Lp,P,h,rising_zero,power_read,rising_succ]
    ring
  | succ n=>
    let a:=shape N
    let u:ℝ:=a+2*(n+1:ℕ)
    let v:ℝ:=((n:ℝ)+1)*(a+n)
    have E:(X*Lp N (n+1))=Lp N (n+2)+C u*Lp N (n+1)+C v*Lp N n:=laguerre_three a n
    rw [←mul_pow,E]
    have Z:(Lp N (n+2)+C u*Lp N (n+1)+C v*Lp N n)^2=
      (Lp N (n+2))^2+C (u^2)*(Lp N (n+1))^2+C (v^2)*(Lp N n)^2+
      C (2*u)*(Lp N (n+2)*Lp N (n+1))+
      C (2*v)*(Lp N (n+2)*Lp N n)+C (2*u*v)*(Lp N (n+1)*Lp N n):=by
      simp only [map_mul,map_pow,map_ofNat]
      ring
    rw [Z]
    simp only [map_add,radial_read_sq,radial_read_C]
    rw [radial_read_cross N2 (show n+2≠n+1 by omega),
      radial_read_cross N2 (show n+2≠n by omega),radial_read_cross N2 (show n+1≠n by omega)]
    simp only [mul_zero,add_zero]
    rw [show n+2=n+1+1 by omega,h_succ (shape N) (n+1),h_succ (shape N) n]
    unfold u v a
    push_cast
    ring

#print axioms radial_state_mean
#print axioms radial_state_second
end AdS5CFT4.Localization.MassLocal
