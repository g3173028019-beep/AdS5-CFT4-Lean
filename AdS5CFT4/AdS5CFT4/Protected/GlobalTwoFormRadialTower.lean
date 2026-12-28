import AdS5CFT4.Protected.GlobalTwoFormCoexactRadial
import AdS5CFT4.Moduli.GlobalKGPolynomial
noncomputable section
namespace AdS5CFT4.Protected.GlobalTwoForm.RadialTower
open Real Polynomial
open AdS5CFT4.Protected.GlobalTwoForm
open AdS5CFT4.Protected.GlobalTwoForm.Coexact (radial radialDer actual_higher_radial_deriv)
open scoped Polynomial
def Acoef(p m w:ℝ):ℝ:=(w^2-p^2-m^2)/(2*m)
def Bcoef(p m w:ℝ):ℝ:=((w+p)^2-m^2)/(2*m)
def Ccoef(p m w:ℝ):ℝ:=(m^2-(w-p)^2)/(2*m)
def freq(l m j:ℕ):ℝ:=(l:ℝ)+1+m+2*j
def Pmode(l m j:ℕ):ℝ[X]:=AdS5CFT4.Moduli.GlobalKG.poly ((m:ℝ)+1) l j
def mate(p m w:ℝ)(P:ℝ[X]):ℝ[X]:=C ((p-Acoef p m w)/Bcoef p m w)*P+C (2/Bcoef p m w)*(X*P.derivative)
lemma mate_eval(p m w x:ℝ)(P:ℝ[X]):(mate p m w P).eval x=((p-Acoef p m w)*P.eval x+2*x*P.derivative.eval x)/Bcoef p m w:=by
 simp [mate];ring
lemma mate_deval(p m w x:ℝ)(P:ℝ[X]):(mate p m w P).derivative.eval x=((p-Acoef p m w+2)*P.derivative.eval x+2*x*P.derivative.derivative.eval x)/Bcoef p m w:=by
 simp [mate,derivative_add,derivative_mul];ring
lemma mate_ode_identity(p m w x:ℝ)(P:ℝ[X])(hm:m≠0)(hB:(w+p)^2-m^2≠0):
 ((p+Acoef p m w)*(1-x)-2*m*x)*(mate p m w P).eval x+2*x*(1-x)*(mate p m w P).derivative.eval x-Ccoef p m w*(1-x)*P.eval x=
 4*x/Bcoef p m w*(x*(1-x)*P.derivative.derivative.eval x+(p+1-(p+m+1)*x)*P.derivative.eval x+(w^2-(p+m)^2)/4*P.eval x):=by
 rw [mate_eval,mate_deval]
 unfold Acoef Bcoef Ccoef
 field_simp [hm,hB] <;>ring
lemma actual_mode_ode(l m j:ℕ)(x:ℝ):
 x*(1-x)*(Pmode l m j).derivative.derivative.eval x+(((l:ℝ)+1)+1-(((l:ℝ)+1)+m+1)*x)*(Pmode l m j).derivative.eval x+((freq l m j)^2-(((l:ℝ)+1)+m)^2)/4*(Pmode l m j).eval x=0:=by
 have H:=AdS5CFT4.Moduli.GlobalKG.jacobi_actual_eval ((m:ℝ)+1) l j x
 unfold AdS5CFT4.Moduli.GlobalKG.eigen at H
 unfold Pmode freq
 linear_combination H
lemma Bpos(l m j:ℕ)(hm:0<m):0<Bcoef ((l:ℝ)+1) m (freq l m j):=by
 unfold Bcoef freq
 have M:0<(m:ℝ):=by exact_mod_cast hm
 have E:0<(freq l m j+((l:ℝ)+1))^2-(m:ℝ)^2:=by
   unfold freq
   nlinarith [show 0≤(l:ℝ) by positivity,show 0≤(j:ℝ) by positivity,show 0≤(l:ℝ)*m by positivity,show 0≤(j:ℝ)*m by positivity]
 exact div_pos E (by positivity)
/-- Actual polynomial evaluated at x=sin²r times the genuine
normalizable mode prefactor. -/
def wave(p m:ℕ)(P:ℝ[X])(r:ℝ):ℝ:=radial p m r*P.eval (Real.sin r^2)
lemma actual_scaled_jet(p m:ℕ)(P:ℝ[X])(r:ℝ)(hp:0<p)(hm:0<m)(hr:0<r)(h1:r<π/2):
 bScale r*deriv (wave p m P) r=((p:ℝ)-m*bScale r^2)*wave p m P r+2*Real.sin r^2*radial p m r*P.derivative.eval (Real.sin r^2):=by
 have D:HasDerivAt (fun s=>P.eval (Real.sin s^2)) (P.derivative.eval (Real.sin r^2)*(2*Real.sin r*Real.cos r)) r:=by
   have J:HasDerivAt (fun s:ℝ=>Real.sin s^2) (2*Real.sin r*Real.cos r) r := by
     convert ((Real.hasDerivAt_sin r).pow 2) using 1 <;> norm_num
   exact (P.hasDerivAt (Real.sin r^2)).comp r J
 unfold wave
 have H := ((actual_higher_radial_deriv p m r hp hm hr h1).mul D).deriv
 change deriv (fun s=>radial p m s*P.eval (Real.sin s^2)) r = _ at H
 rw [H]
 unfold radialDer bScale
 field_simp [(sin_positive r hr h1).ne',(cos_positive r hr h1).ne'] <;>ring
lemma b_square(r:ℝ)(hr:0<r)(h1:r<π/2):bScale r^2*(1-Real.sin r^2)=Real.sin r^2:=by
 unfold bScale
 rw [show 1-Real.sin r^2=Real.cos r^2 by nlinarith [Real.sin_sq_add_cos_sq r]]
 field_simp [(cos_positive r hr h1).ne']
def U(l m j:ℕ):ℝ→ℝ:=wave (l+1) m (Pmode l m j)
def V(l m j:ℕ):ℝ→ℝ:=wave (l+1) m (mate ((l:ℝ)+1) m (freq l m j) (Pmode l m j))
theorem actual_diagonal_jets(l m j:ℕ)(hm:0<m)(r:ℝ)(hr:0<r)(h1:r<π/2):
 let p:ℝ:=l+1
 let w:=freq l m j
 let b:=bScale r
 b*deriv (U l m j) r=(Acoef p m w-m*b^2)*U l m j r+Bcoef p m w*V l m j r ∧
 b*deriv (V l m j) r=Ccoef p m w*U l m j r-(Acoef p m w-m*b^2)*V l m j r:=by
 dsimp
 have hB:=Bpos l m j hm
 have hM:(m:ℝ)≠0:=by exact_mod_cast hm.ne'
 have hnum:(freq l m j+((l:ℝ)+1))^2-(m:ℝ)^2≠0:=by
   intro H;unfold Bcoef at hB;rw [H,zero_div] at hB;linarith
 constructor
 · unfold U V
   rw [actual_scaled_jet _ _ _ _ (by omega) hm hr h1]
   unfold wave
   push_cast
   rw [mate_eval]
   field_simp [hB.ne'] <;>ring
 · unfold U V
   rw [actual_scaled_jet _ _ _ _ (by omega) hm hr h1]
   unfold wave
   push_cast
   have E:=mate_ode_identity ((l:ℝ)+1) (m:ℝ) (freq l m j) (Real.sin r^2) (Pmode l m j) hM hnum
   rw [actual_mode_ode,mul_zero] at E
   have X:=b_square r hr h1
   have N:1-Real.sin r^2≠0:=by rw [show 1-Real.sin r^2=Real.cos r^2 by nlinarith [Real.sin_sq_add_cos_sq r]];exact (pow_pos (cos_positive r hr h1) 2).ne'
   apply mul_right_cancel₀ N
   linear_combination (radial (l+1) m r)*E-2*(m:ℝ)*radial (l+1) m r*((mate ((l:ℝ)+1) m (freq l m j) (Pmode l m j)).eval (Real.sin r^2))*X
/-- Original physical three real coexact first-order equations after
f=−iF,g=G,h=H, time dependence e^(iωt). -/
theorem original_rows(p m w a b u v du dv:ℝ)(hm:m≠0)(hb:b≠0)(metric:a^2=1+b^2)
 (E:b*du=(Acoef p m w-m*b^2)*u+Bcoef p m w*v)
 (J:b*dv=Ccoef p m w*u-(Acoef p m w-m*b^2)*v):
 let F:ℝ:=(u-v)/2
 let H:ℝ:=(u+v)/2
 let G:ℝ:=(p*F-w*H)/(m*b)
 (du+dv)/2+p*G= -m*b*F ∧ w*H-p*F= -m*b*G ∧ (du-dv)/2+w*G= -m*a^2/b*H:=by
 dsimp
 have U:du=((Acoef p m w-m*b^2)*u+Bcoef p m w*v)/b:=(eq_div_iff hb).2 (by simpa [mul_comm] using E)
 have V:dv=(Ccoef p m w*u-(Acoef p m w-m*b^2)*v)/b:=(eq_div_iff hb).2 (by simpa [mul_comm] using J)
 rw [U,V]
 unfold Acoef Bcoef Ccoef
 rw [metric]
 refine ⟨?_,?_,?_⟩ <;> field_simp [hm,hb] <;>ring <;>simp
#print axioms actual_diagonal_jets
#print axioms original_rows
end AdS5CFT4.Protected.GlobalTwoForm.RadialTower
