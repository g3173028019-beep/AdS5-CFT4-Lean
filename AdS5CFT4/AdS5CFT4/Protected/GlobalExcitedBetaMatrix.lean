import AdS5CFT4.Protected.GlobalExcitedProfiles
/-! Exact real radial contact moments and the normalized two × two
first-excited singlet interaction matrix. The weight is the actual
global invariant volume times four measured ground-wave factors.
Every entry follows from positive Beta integrals, not a fitted
conformal descendant eigenvalue. -/
noncomputable section
namespace AdS5CFT4.Protected.GlobalQuartic.Excited
open Real MeasureTheory
open scoped Interval

def moment(Δ:ℝ)(n:ℕ):ℝ:=∫x in (0:ℝ)..1,x^(n+1)*(1-x)^(2*Δ-3)
def density(Δ:ℝ)(x:ℝ):ℝ:=x*(1-x)^(2*Δ-3)

lemma moment_integrable{Δ:ℝ}(hΔ:2≤Δ)(n:ℕ):
 IntervalIntegrable (fun x:ℝ=>x^(n+1)*(1-x)^(2*Δ-3)) volume 0 1:=by
 apply Continuous.intervalIntegrable
 have H:0≤2*Δ-3:=by linarith
 fun_prop (disch:=exact H)

lemma moment0{Δ:ℝ}(hΔ:2≤Δ):moment Δ 0=1/((2*Δ-2)*(2*Δ-1)):=by
 simpa [moment] using ground_beta hΔ

lemma moment1{Δ:ℝ}(hΔ:2≤Δ):moment Δ 1=moment Δ 0/Δ:=by
 have H:=AdS5CFT4.Protected.Witten.Contact.beta_integral (u:=3) (v:=2*Δ-2) (by norm_num) (by linarith)
 simp only [show (3:ℝ)-1=2 by norm_num,Real.rpow_ofNat,show 2*Δ-2-1=2*Δ-3 by ring] at H
 change moment Δ 1=_ at H
 rw [H,moment0 hΔ]
 have p:0<2*Δ-2:=by linarith
 have q:0<2*Δ-1:=by linarith
 have r:0<2*Δ:=by linarith
 rw [show 3+(2*Δ-2)=2*Δ+1 by ring,Gamma_add_one r.ne',
  show Gamma (2*Δ)=(2*Δ-1)*Gamma (2*Δ-1) by convert Gamma_add_one q.ne' using 1 <;>congr 1 <;>ring,
  show Gamma (2*Δ-1)=(2*Δ-2)*Gamma (2*Δ-2) by convert Gamma_add_one p.ne' using 1 <;>congr 1 <;>ring]
 norm_num
 rw [←mul_inv_rev,←one_div,div_div]
 apply (div_eq_div_iff (by positivity [Gamma_pos_of_pos p]) (by positivity)).2
 ring

lemma moment2{Δ:ℝ}(hΔ:2≤Δ):moment Δ 2=3*moment Δ 0/(Δ*(2*Δ+1)):=by
 have H:=AdS5CFT4.Protected.Witten.Contact.beta_integral (u:=4) (v:=2*Δ-2) (by norm_num) (by linarith)
 simp only [show (4:ℝ)-1=3 by norm_num,Real.rpow_ofNat,show 2*Δ-2-1=2*Δ-3 by ring] at H
 change moment Δ 2=_ at H
 rw [H,moment0 hΔ]
 have p:0<2*Δ-2:=by linarith
 have q:0<2*Δ-1:=by linarith
 have r:0<2*Δ:=by linarith
 have s:0<2*Δ+1:=by linarith
 rw [show 4+(2*Δ-2)=(2*Δ+1)+1 by ring,Gamma_add_one s.ne',Gamma_add_one r.ne',
  show Gamma (2*Δ)=(2*Δ-1)*Gamma (2*Δ-1) by convert Gamma_add_one q.ne' using 1 <;>congr 1 <;>ring,
  show Gamma (2*Δ-1)=(2*Δ-2)*Gamma (2*Δ-2) by convert Gamma_add_one p.ne' using 1 <;>congr 1 <;>ring]
 norm_num
 rw [←mul_inv_rev,←one_div,←mul_div_assoc,div_div]
 apply (div_eq_div_iff (by positivity [Gamma_pos_of_pos p]) (by positivity)).2
 ring

def profile(Δ:ℝ)(i:Fin 2)(x:ℝ):ℝ:=if i=0 then profileA Δ x else profileB Δ x
def radialMatrix(Δ:ℝ)(i j:Fin 2):ℝ:=∫x in (0:ℝ)..1,density Δ x*profile Δ i x*profile Δ j x

lemma radial_matrix_AA{Δ:ℝ}(hΔ:2≤Δ):
 radialMatrix Δ 0 0=moment Δ 0*((3*Δ+1)/(2*Δ+1)):=by
 have H:0≤Δ/(Δ-1):=div_nonneg (by linarith) (by linarith)
 have E(x:ℝ):density Δ x*profile Δ 0 x*profile Δ 0 x=
 (Δ/(Δ-1))*(4*(x^(0+1:ℕ)*(1-x)^(2*Δ-3))-4*(Δ+1)*(x^(1+1:ℕ)*(1-x)^(2*Δ-3))+
  (Δ+1)^2*(x^(2+1:ℕ)*(1-x)^(2*Δ-3))):=by
   simp [profile,profileA,density]
   have S:=sq_sqrt H
   linear_combination (x*(1-x)^(2*Δ-3)*(2-(Δ+1)*x)^2)*S
 unfold radialMatrix
 simp_rw [E]
 rw [intervalIntegral.integral_const_mul,
  intervalIntegral.integral_add (((moment_integrable hΔ 0).const_mul 4).sub ((moment_integrable hΔ 1).const_mul (4*(Δ+1)))) ((moment_integrable hΔ 2).const_mul _),
  intervalIntegral.integral_sub ((moment_integrable hΔ 0).const_mul _) ((moment_integrable hΔ 1).const_mul _)]
 simp only [intervalIntegral.integral_const_mul]
 change Δ/(Δ-1)*(4*moment Δ 0-4*(Δ+1)*moment Δ 1+(Δ+1)^2*moment Δ 2)=_
 rw [moment1 hΔ,moment2 hΔ]
 field_simp [show Δ≠0 by linarith,show Δ-1≠0 by linarith,show 2*Δ+1≠0 by linarith]
 ring

lemma radial_matrix_AB{Δ:ℝ}(hΔ:2≤Δ):
 radialMatrix Δ 0 1=moment Δ 0*(sqrt (Δ*(Δ-1))/(2*Δ+1)):=by
 have E(x:ℝ):density Δ x*profile Δ 0 x*profile Δ 1 x=
 (Δ*sqrt (Δ/(Δ-1)))*(2*(x^(1+1:ℕ)*(1-x)^(2*Δ-3))-(Δ+1)*(x^(2+1:ℕ)*(1-x)^(2*Δ-3))):=by
   simp [profile,profileA,profileB,density]
   ring
 unfold radialMatrix
 simp_rw [E]
 rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub ((moment_integrable hΔ 1).const_mul _) ((moment_integrable hΔ 2).const_mul _),
   intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
 change Δ*sqrt (Δ/(Δ-1))*(2*moment Δ 1-(Δ+1)*moment Δ 2)=_
 rw [moment1 hΔ,moment2 hΔ]
 have A:0<Δ-1:=by linarith
 have H:0≤Δ:=by linarith
 have J:sqrt (Δ/(Δ-1))*(Δ-1)=sqrt (Δ*(Δ-1)):=by
  rw [sqrt_div H,sqrt_mul H]
  field_simp [(sqrt_pos.mpr A).ne']
  rw [sq_sqrt A.le]
 rw [←J]
 field_simp [show Δ≠0 by linarith,show 2*Δ+1≠0 by linarith] <;>ring

lemma radial_matrix_BA{Δ:ℝ}(hΔ:2≤Δ):
 radialMatrix Δ 1 0=moment Δ 0*(sqrt (Δ*(Δ-1))/(2*Δ+1)):=by
 rw [←radial_matrix_AB hΔ]
 unfold radialMatrix
 apply intervalIntegral.integral_congr
 intro x _;ring

lemma radial_matrix_BB{Δ:ℝ}(hΔ:2≤Δ):
 radialMatrix Δ 1 1=moment Δ 0*(3*Δ/(2*Δ+1)):=by
 have E(x:ℝ):density Δ x*profile Δ 1 x*profile Δ 1 x=
 Δ^2*(x^(2+1:ℕ)*(1-x)^(2*Δ-3)):=by simp [profile,profileB,density];ring
 unfold radialMatrix
 simp_rw [E]
 rw [intervalIntegral.integral_const_mul]
 change Δ^2*moment Δ 2=_
 rw [moment2 hΔ]
 field_simp [show Δ≠0 by linarith,show 2*Δ+1≠0 by linarith] <;>ring

#print axioms radial_matrix_AA
#print axioms radial_matrix_AB
#print axioms radial_matrix_BB
end AdS5CFT4.Protected.GlobalQuartic.Excited
