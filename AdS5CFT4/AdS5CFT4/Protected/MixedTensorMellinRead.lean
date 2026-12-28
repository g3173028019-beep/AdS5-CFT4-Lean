import AdS5CFT4.Protected.MixedTensorFourContact
import AdS5CFT4.Protected.MixedProcaMellinRead
/-! Gamma-slot comparison of the actual complete off-shell tensor
inverse against the standard unequal-weight contact Mellin transform
(explicit independent analytic input, as for MixedProcaMellinRead).
The double mark with one factor Q_ab cancels the exchanged-pair
Gamma shift, hence supplies an actual regular contact piece rather
than a pole. The other four terms yield the degree-two massive
spin Mack numerator, including its p-dependent longitudinal terms. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.Graviton.MixedTensor.MellinRead
open Real VectorExchange.Mixed.MellinRead
lemma c_double{p:ℝ}(hp:2≤p):
 coeff 1 (p+1) 3 (p+1)=C0 p/(2*p) ∧
 coeff 2 p 3 (p+1)=C0 p/2 ∧
 coeff 3 (p-1) 3 (p+1)=(p-1)/4*C0 p:=by
 unfold coeff C0
 rw [show (1+(p+1)+3+(p+1)-4)/2=p+1 by ring,
  show (2+p+3+(p+1)-4)/2=p+1 by ring,
  show (3+(p-1)+3+(p+1)-4)/2=p+1 by ring]
 simp only [Gamma_one,gamma2,gamma3,Gamma_add_one (by linarith:p≠0)]
 have F:Gamma p≠0:=(Gamma_pos_of_pos (by linarith)).ne'
 have E:Gamma (p-1)≠0:=(Gamma_pos_of_pos (by linarith)).ne'
 constructor
 · field_simp [F,show p≠0 by linarith] <;>ring
 constructor
 · field_simp [F,show p≠0 by linarith] <;>ring
 · simp_rw [gamma_pred hp]
   field_simp [E,show p-1≠0 by linarith,show p≠0 by linarith] <;>ring
def oneShift(t:ℝ):ℝ:=Gamma (t+1)/Gamma t
lemma one_shift{t:ℝ}(ht:0<t):oneShift t=t:=by
 rw [oneShift,Gamma_add_one ht.ne'];field_simp [(Gamma_pos_of_pos ht).ne']
def doubleShift(d x y:ℝ):ℝ:=shiftRatio d x*oneShift y
lemma double_shift{d x y:ℝ}(hd:1<d)(hx:0<x)(hy:0<y):doubleShift d x y=x*y/(d-1):=by
 rw [doubleShift,shifted_ratio hd hx,one_shift hy];ring
def tensorTransform(p s t u:ℝ):ℝ:= -32*p^2/((p+1)*(p+2))*(
 coeff 1 (p+1) 3 (p+1)*doubleShift (dab p s) (dae p u) (dbe p t)-
 coeff 2 p 3 (p+1)*doubleShift (dab p s) (dae p u) (dae p u)-
 coeff 2 p 3 (p+1)*doubleShift (dab p s) (dac t) (dbe p t)+
 coeff 3 (p-1) 3 (p+1)*doubleShift (dab p s) (dac t) (dae p u)+
 coeff 2 p 3 (p+1)*oneShift (dab p s))
def numerator(p s t u:ℝ):ℝ:=dae p u*dbe p t/(2*p)-(dae p u)^2/2-
 dac t*dbe p t/2+(p-1)/4*dac t*dae p u
/-- The explicitly integrated spin-two exchange gives the regular
term δ_ce/2 as well as the spin-two pole in the real Gamma patch. -/
theorem reduced_tensor{p s t u:ℝ}(hp:2≤p)(hs:s<p)(ht:t<4)(hu:u<p+2):
 tensorTransform p s t u= -32*p^2/((p+1)*(p+2))*C0 p*(2*numerator p s t u/(p-s)+dab p s/2):=by
 obtain ⟨A,B,C⟩:=c_double hp
 have h1:1<dab p s:=by unfold dab;linarith
 have h2:0<dac t:=by unfold dac;linarith
 have h3:0<dae p u:=by unfold dae;linarith
 have h4:0<dbe p t:=by unfold dbe;linarith
 have h5:0<dab p s:=by linarith
 unfold tensorTransform numerator
 simp only [A,B,C,double_shift h1 h3 h4,double_shift h1 h3 h3,double_shift h1 h2 h4,double_shift h1 h2 h3,one_shift h5]
 simp_rw [show dab p s-1=(p-s)/2 by unfold dab;ring]
 field_simp [show p≠0 by linarith,show p-s≠0 by linarith,show p+1≠0 by linarith,show p+2≠0 by linarith] <;>ring
/-- At the physical first pole, x=δ_ae. The resulting massive
spin-two numerator is a genuine degree-two polynomial. -/
theorem spin_two_numerator{p t u x:ℝ}(hp:2≤p)(h:t+u=p+4)(hx:x=(t-2)/2):
 numerator p p t u= -(p+1)*(p+2)/(4*p)*x^2+(3*p^2+p-2)/(4*p)*x-(p-1)/2:=by
 unfold numerator dae dbe dac
 have E1:(p+2-u)/2=x:=by linarith
 have E2:(2*p-t)/2=p-1-x:=by linarith
 have E3:(4-t)/2=1-x:=by linarith
 rw [E1,E2,E3]
 field_simp [show p≠0 by linarith] <;>ring
theorem stress_special(t u x:ℝ)(h:t+u=6)(hx:x=(t-2)/2):numerator 2 2 t u= -(3*x^2-3*x+1)/2:=by
 rw [spin_two_numerator (p:=2) (by norm_num) (by linarith) hx]
 norm_num;ring
end AdS5CFT4.Protected.Witten.Graviton.MixedTensor.MellinRead
#print axioms AdS5CFT4.Protected.Witten.Graviton.MixedTensor.MellinRead.reduced_tensor
#print axioms AdS5CFT4.Protected.Witten.Graviton.MixedTensor.MellinRead.stress_special
