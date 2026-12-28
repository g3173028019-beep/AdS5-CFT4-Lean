import AdS5CFT4.Moduli.GlobalKGNorm
import AdS5CFT4.Moduli.GlobalKGBoundary
/-! Exact boundary endpoint of the actual regular global radial
polynomial. The polynomial was normalized to one at the origin,
not to a standard Jacobi value. Derive the true x=1 value directly
from the independently verified polynomial ODE and derivative shift,
then use the measured KG radial norm rather than fitting its residue. -/
noncomputable section
namespace AdS5CFT4.Protected.GlobalCylinder
open AdS5CFT4.Moduli.GlobalKG Real Polynomial
open scoped Polynomial

theorem endpoint_formula {Δ:ℝ}(hΔ:2≤Δ)(l n:ℕ):
 (poly Δ l n).eval 1=(-1:ℝ)^n*Gamma (n+Δ-1)*Gamma ((l:ℝ)+2)/
  (Gamma (Δ-1)*Gamma ((n:ℝ)+l+2)):=by
 induction n generalizing Δ l with
 | zero =>
   have U:poly Δ l 0=1:=by
     ext j
     change (poly Δ l 0).coeff j=(1:ℝ[X]).coeff j
     cases j with
     | zero => simp [normalized_mode]
     | succ j =>
       rw [(exact_polynomial_degree (by linarith : 0<Δ) l 0).2 (j+1) (by omega)]
       rw [Polynomial.coeff_one,if_neg (Nat.succ_ne_zero j)]
   rw [U]
   simp
   field_simp [(Gamma_pos_of_pos (show 0<Δ-1 by linarith)).ne',
    (Gamma_pos_of_pos (show 0<(l:ℝ)+2 by positivity)).ne']
 | succ n ih =>
   have E:=jacobi_actual_eval Δ l (n+1) 1
   rw [derivative_shift,eval_mul,eval_C] at E
   simp only [sub_self,mul_zero,zero_mul,add_zero,one_mul,zero_add] at E
   have ep:0<eigen Δ l (n+1):=by unfold eigen;positivity
   have Lp:0<(l:ℝ)+2:=by positivity
   have D:(poly Δ l (n+1)).eval 1=-(Δ-1)/((l:ℝ)+2)*(poly (Δ+1) (l+1) n).eval 1:=by
     apply mul_left_cancel₀ ep.ne'
     linear_combination E
   rw [D,ih (by linarith : 2≤Δ+1)]
   push_cast
   rw [pow_succ,show Δ+1-1=Δ by ring,
     show Gamma Δ=(Δ-1)*Gamma (Δ-1) by
       convert Gamma_add_one (show Δ-1≠0 by linarith) using 1 <;> congr 1 <;>ring,
     show (l:ℝ)+1+2=(l+2)+1 by ring,Gamma_add_one Lp.ne',
     show (n:ℝ)+(Δ+1)-1=(n+1)+Δ-1 by ring,
     show (n:ℝ)+(l+1)+2=(n+1)+l+2 by ring]
   field_simp [Lp.ne',show Δ-1≠0 by linarith,
     (Gamma_pos_of_pos (show 0<Δ-1 by linarith)).ne',
     (Gamma_pos_of_pos (show 0<(n:ℝ)+1+l+2 by positivity)).ne']

/-- Two actual asymptotic mode amplitudes divided by the positive
frequency KG product, prior to angular projection. -/
def radialResidue(L Δ:ℝ)(l n:ℕ):ℝ:=
 (poly Δ l n).eval 1^2 / measuredKGnorm L Δ l n

theorem physical_radialResidue {L Δ:ℝ}(hL:0<L)(hΔ:2≤Δ)(l n:ℕ):
 radialResidue L Δ l n=Gamma (n+Δ-1)*Gamma (n+l+Δ)/
  ((n.factorial:ℝ)*Gamma (Δ-1)^2*Gamma (n+l+2)*L^3):=by
 unfold radialResidue
 rw [endpoint_formula hΔ,(positive_measured_KGnorm hL hΔ l n).1]
 unfold closedNorm genericNorm omega
 rw [div_pow,mul_pow,mul_pow,show ((-1:ℝ)^n)^2=1 by rw [←pow_mul,Nat.mul_comm,pow_mul];norm_num]
 have A:0<Δ-1:=by linarith
 have B:0<(n:ℝ)+Δ-1:=by linarith [show 0≤(n:ℝ) by positivity]
 have C:0<(l:ℝ)+2:=by positivity
 have D:0<(n:ℝ)+l+2:=by positivity
 have E:0<(n:ℝ)+l+Δ:=by linarith [show 0≤(n:ℝ) by positivity,show 0≤(l:ℝ) by positivity]
 have W:0<Δ+l+2*(n:ℝ):=by linarith [show 0≤(n:ℝ) by positivity,show 0≤(l:ℝ) by positivity]
 rw [show 2*(n:ℝ)+(l+2)+(Δ-1)-1=Δ+l+2*n by ring,
   show (n:ℝ)+(l+2)=n+l+2 by ring,show (n:ℝ)+(Δ-1)=n+Δ-1 by ring,
   show (n:ℝ)+l+2+(Δ-1)-1=n+l+Δ by ring]
 field_simp [hL.ne',W.ne',(Gamma_pos_of_pos A).ne',(Gamma_pos_of_pos B).ne',
   (Gamma_pos_of_pos C).ne',(Gamma_pos_of_pos D).ne',(Gamma_pos_of_pos E).ne',
   show (n.factorial:ℝ)≠0 by positivity]
 <;>ring

#print axioms endpoint_formula
#print axioms physical_radialResidue
end AdS5CFT4.Protected.GlobalCylinder
