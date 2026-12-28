import Mathlib
noncomputable section
namespace AdS5CFT4.Moduli.CoulombTwoLoopF6
open Real Matrix Set MeasureTheory
open scoped Interval BigOperators
/-- Four odd forms in basis (D1_1 W,D1_2 W,D2_1 W,D2_2 W). The top exterior coefficient is det. -/
def oddProjection(a b c d:ℂ):Matrix (Fin 4) (Fin 4) ℂ:=
  !![a,0,b,0;0,a,0,b;c,0,d,0;0,c,0,d]
theorem actual_odd_det(a b c d:ℂ):(oddProjection a b c d).det=(a*d-b*c)^2:=by
  rw [Matrix.det_succ_row_zero,Fin.sum_univ_four]
  simp [oddProjection,Matrix.det_fin_three,Matrix.submatrix,Fin.succAbove,Fin.succ]
  ring
/-- The true top form ratio in modern Eq4.30 has removable angular zero. -/
theorem eight_angular_cancel {a b c d:ℂ}(h:a*d-b*c≠0):
    (oddProjection a b c d).det/(a*d-b*c)^2=1:=by rw [actual_odd_det];exact div_self (pow_ne_zero _ h)
 
theorem unit_plus_case:(oddProjection (3/5) (4/5) (3/5) (4/5)).det=0 ∧
    (((3/5:ℂ)*(4/5)+(4/5)*(3/5))^2)=576/625:=by rw [actual_odd_det];norm_num

def heat(m:ℝ):ℝ:=∫s in Ioi (0:ℝ),s*exp (-(m*s))
theorem actual_heat {m:ℝ}(hm:0 < m):heat m=1/m^2:=by
  have E:=Real.integral_rpow_mul_exp_neg_mul_Ioi (a:=2) (r:=m) (by norm_num) hm
  norm_num [Real.Gamma_nat_eq_factorial] at E
  simpa [heat] using E
/-- Eq4.32 after replacing W by e W, coefficient of (D⁺W)². -/
def loop(e w b:ℝ):ℝ:=e^3*b*heat (e^2*w*b)/(4*(4*π)^2)
theorem actual_loop {e w b:ℝ}(he:0<e)(hw:0<w)(hb:0<b):
    loop e w b=1/(4*(4*π)^2*e*w^2*b):=by
  rw [loop,actual_heat (by positivity)];field_simp [he.ne',hw.ne',hb.ne',Real.pi_ne_zero] <;> ring
/-- Original Cartan eigenvalues H₀=diag(N−1,−1,…)/√(N(N−1)). -/
def e (N:ℝ):ℝ:=N/sqrt (N*(N-1))
lemma e_pos {N:ℝ}(hN:1<N):0<e N:=by
  have H:0<N-1:=by linarith
  have P:0<N:=by linarith
  unfold e;positivity
lemma e_sq {N:ℝ}(hN:1<N):e N^2=N/(N-1):=by
  have h:0<N:=by linarith
  have H:0<N-1:=by linarith
  unfold e;rw [div_pow,Real.sq_sqrt (by positivity)]
  field_simp [h.ne',H.ne'] <;> ring

def oneLoop(N:ℝ):ℝ:=(N-1)/(4*π)^2
/-- Eq4.30 after actual harmonic numerator cancellation. The 1/2 is Re in Eq1.7. -/
theorem finite_color_eight {N w b:ℝ}(hN:1<N)(hw:0<w)(hb:0<b):
    N*(N-1)/2*(loop (e N) w b)^2=(1/2)*(oneLoop N/(4*w^2*b))^2:=by
  have h:0<N:=by linarith
  have H:0<N-1:=by linarith
  have E:0<e N:=e_pos hN
  calc _=N*(N-1)/(2*16*(4*π)^4*(e N)^2*w^4*b^2):=by
         rw [actual_loop E hw hb]
         field_simp [E.ne',hw.ne',hb.ne',Real.pi_ne_zero] <;>ring
       _=_:=by rw [e_sq hN];unfold oneLoop;field_simp [h.ne',H.ne',hw.ne',hb.ne',Real.pi_ne_zero] <;>ring
/-- This is the physical selected holomorphic Λ slope after removing Re's half. -/
theorem coefficient_distinction {N:ℝ}(hN:1<N): (oneLoop N)^2/3≠(oneLoop N)^2:=by
  have H:0<oneLoop N:=by unfold oneLoop;positivity
  nlinarith [sq_pos_of_pos H]

/-- Older Eq4.13 scalar bracket polynomial, with A=(v⁻w⁻)(v⁺w⁺), B=(v⁺w⁻)(v⁻w⁺). -/
def oldPoly(A B:ℝ):ℝ:=2+2*A-4*A*B-4*B-6*B^2-3*A^2
theorem actual_pluecker(a b c d p q r s:ℂ):
    (a*d-b*c)*(p*s-q*r)-(a*s-b*r)*(p*d-q*c)=(a*q-b*p)*(c*s-d*r):=by ring
/-- Set A=1+B by the true Pluecker identity for determinant-one harmonics. -/
theorem old_reduction(B:ℝ):oldPoly (1+B) B=1-12*B-13*B^2:=by unfold oldPoly;ring
theorem measure_difference:oldPoly (1+(-1/2)) (-1/2:ℝ)≠1-4*(-1/2)+(-1/2)^2:=by norm_num [oldPoly]
/-- Relative Haar chart, t=|w₂|², two phases α,β on unit S³. -/
def chart(t:ℝ):Matrix (Fin 3) (Fin 3) ℝ:= !![1/(4*t*(1-t)),0,0;0,1-t,0;0,0,t]
theorem actual_chart_det {t:ℝ}(h0:0<t)(h1:t<1):(chart t).det=1/4:=by
  norm_num [chart,Matrix.det_fin_three]
  field_simp [h0.ne',show 1-t≠0 by linarith] <;> ring
/-- Haar density normalized by 2π²; integrating the two phases gives 1. -/
theorem haar_radial_density {t:ℝ}(h0:0<t)(h1:t<1):
    (2*π)^2*sqrt ((chart t).det)/(2*π^2)=1:=by
  rw [actual_chart_det h0 h1,show (1/4:ℝ)=(1/2)^2 by norm_num,Real.sqrt_sq (by norm_num:0≤(1/2:ℝ))]
  field_simp [Real.pi_ne_zero] <;> ring
/-- A direct genuine Haar moment counterexample to old B.5, n=2. -/
theorem actual_Haar_second:(∫t in (0:ℝ)..1,t^2)=1/3:=by rw [integral_pow];norm_num
 
theorem alternate_Haar:(∫t in (0:ℝ)..1,t^2*oldPoly t (t-1))=9/10:=by
  have H:(fun t:ℝ=>t^2*oldPoly t (t-1))=(fun t=>14*t^3-13*t^4):=by funext t;unfold oldPoly;ring
  have C1:Continuous (fun t:ℝ=>14*t^3):=by fun_prop
  have C2:Continuous (fun t:ℝ=>13*t^4):=by fun_prop
  rw [H,intervalIntegral.integral_sub (C1.intervalIntegrable ..) (C2.intervalIntegrable ..),intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,integral_pow,integral_pow]
  norm_num
#print axioms actual_odd_det
#print axioms actual_heat
#print axioms finite_color_eight
#print axioms old_reduction
#print axioms haar_radial_density
#print axioms alternate_Haar
end AdS5CFT4.Moduli.CoulombTwoLoopF6
