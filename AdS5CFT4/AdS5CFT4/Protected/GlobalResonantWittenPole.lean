import AdS5CFT4.Protected.GlobalResonantCubicOverlap
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
noncomputable section
namespace AdS5CFT4.Protected.GlobalResonantCubic
open Real MeasureTheory Filter Set
open AdS5CFT4.Protected.Witten AdS5CFT4.Protected.Witten.Contact
open AdS5CFT4.Protected.GlobalQuartic
open AdS5CFT4.Protected.GlobalCubicExchange (boundaryResponse unitLeg actual_unit_leg)
open scoped Topology

def detData(a p:ℝ)(ha:3≤a)(hp:0<p)(h1:p<1):Data 4:=
 ⟨p,a-p,a-p,hp,by linarith,by linarith,by norm_num;linarith⟩
lemma dims(a p:ℝ)(ha:3≤a)(hp:0<p)(h1:p<1):
 (detData a p ha hp h1).a=a ∧ (detData a p ha hp h1).b=a ∧ (detData a p ha hp h1).c=2*a-2*p ∧ (detData a p ha hp h1).u=2*a-p-2:=by
 unfold detData Data.a Data.b Data.c Data.u;push_cast
 exact ⟨by ring,by ring,by ring,by ring⟩
def rawGamma (a p:ℝ):ℝ:=π^2/2*(Gamma (2*a-p-2)*Gamma p*(Gamma (a-p))^2)/(Gamma a^2*Gamma (2*a-2*p))
def regGamma (a p:ℝ):ℝ:=π^2*(Gamma (2*a-p-2)*Gamma (p+1)*(Gamma (a-p))^2)/(Gamma a^2*Gamma (2*a-2*p))
lemma actual_raw(a p:ℝ)(ha:3≤a)(hp:0<p)(h1:p<1):contactCoefficient (detData a p ha hp h1)=rawGamma a p:=by
 obtain ⟨A,B,C,U⟩:=dims a p ha hp h1
 rw [contactCoefficient,A,B,C,U,show ((4:ℕ):ℝ)/2=2 by norm_num,rpow_two]
 unfold rawGamma
 change π^2/2*(Gamma (2*a-p-2)*Gamma p*Gamma (a-p)*Gamma (a-p))/(Gamma a*Gamma a*Gamma (2*a-2*p))=_
 rw [pow_two (Gamma a),pow_two (Gamma (a-p))];ring
lemma gamma_scaled(a p:ℝ)(hp:0<p):2*p*rawGamma a p=regGamma a p:=by
 unfold rawGamma regGamma;rw [Gamma_add_one hp.ne'];ring
def closedNorm(L a:ℝ):ℝ:=(a-1)/(2*π^2*L^3)
lemma unitLeg_closed{L a:ℝ}(hL:0<L)(ha:2<a):unitLeg L a=sqrt (closedNorm L a):=by
 rw [actual_unit_leg hL ha,actual_norm_factor hL ha.le];rfl
def movingC(L a p g:ℝ):ℝ:=g*L^5*rawGamma a p*closedNorm L a*sqrt (closedNorm L (2*a-2*p))
def regC(L a p g:ℝ):ℝ:=g*L^5*regGamma a p*closedNorm L a*sqrt (closedNorm L (2*a-2*p))

theorem actual_unit_positions{L a p:ℝ}(hL:0<L)(ha:3≤a)(hp:0<p)(h1:p<1)(g:ℝ)
 {x y w:E4}(hxy:x≠y)(hyw:y≠w)(hxw:x≠w):
 L^5*(∫Z,D5 (detData a p ha hp h1) g x y w Z ∂halfSpace 4)/
 ((sqrt (boundaryResponse L a))^2*sqrt (boundaryResponse L (2*a-2*p)))=
 movingC L a p g*angularShape (detData a p ha hp h1) x y w:=by
 obtain ⟨A,B,C,U⟩:=dims a p ha hp h1
 rw [(normalized_three (d:=detData a p ha hp h1) (by rw [A];linarith) (by rw [B];linarith) (by rw [C];linarith) g hxy hyw hxw).2,A,B,C,actual_raw a p ha hp h1]
 calc _=g*L^5*rawGamma a p*(unitLeg L a)^2*unitLeg L (2*a-2*p)*angularShape (detData a p ha hp h1) x y w:=by unfold unitLeg;ring
      _=_:=by
       rw [unitLeg_closed hL (by linarith:2<a),unitLeg_closed hL (by linarith:2<2*a-2*p),sq_sqrt (by unfold closedNorm;positivity [show 0<a-1 by linarith])]
       rfl
lemma gamma_cont{t:ℝ}(ht:0<t):ContinuousAt Gamma t:=
 (Real.differentiableAt_Gamma (fun n=>by have h:(0:ℝ)≤n:=Nat.cast_nonneg n;linarith)).continuousAt
lemma reg_cont(a:ℝ)(ha:3≤a):ContinuousAt (regGamma a) 0:=by
 have Ga (f:ℝ→ℝ)(hf:ContinuousAt f 0)(h:0<f 0):ContinuousAt (fun p=>Gamma (f p)) 0:=(gamma_cont h).comp hf
 have ga:=Ga (fun p=>2*a-p-2) (by fun_prop) (by linarith)
 have gb:=Ga (fun p:ℝ=>p+1) (by fun_prop) (by norm_num)
 have gc:=Ga (fun p=>a-p) (by fun_prop) (by linarith)
 have gd:=Ga (fun p=>2*a-2*p) (by fun_prop) (by linarith)
 have den:Gamma a^2*Gamma (2*a-2*0)≠0:=mul_ne_zero (pow_ne_zero _ (Gamma_pos_of_pos (by linarith)).ne') (Gamma_pos_of_pos (by linarith)).ne'
 unfold regGamma
 exact ((continuousAt_const (y:=π^2)).mul ((ga.mul gb).mul (gc.pow 2))).div ((continuousAt_const (y:=Gamma a^2)).mul gd) den
lemma reg_zero(a:ℝ)(ha:3≤a):regGamma a 0=π^2/((2*a-2)*(2*a-1)):=by
 have H:Gamma (2*a)=(2*a-1)*Gamma (2*a-1):=by convert Gamma_add_one (show 2*a-1≠0 by linarith) using 1 <;>congr 1 <;>ring
 have J:Gamma (2*a-1)=(2*a-2)*Gamma (2*a-2):=by convert Gamma_add_one (show 2*a-2≠0 by linarith) using 1 <;>congr 1 <;>ring
 simp only [regGamma,sub_zero,mul_zero,zero_add,Gamma_one,mul_one,H,J]
 have G : Gamma (-2+a*2) ≠ 0 := (Gamma_pos_of_pos (by linarith)).ne'
 have K : a*Gamma (-2+a*2)-Gamma (-2+a*2) ≠ 0 := by
   rw [show a*Gamma (-2+a*2)-Gamma (-2+a*2)=(a-1)*Gamma (-2+a*2) by ring]
   exact mul_ne_zero (by linarith) G
 field_simp [show 2*a-1≠0 by linarith,show 2*a-2≠0 by linarith,(Gamma_pos_of_pos (show 0<a by linarith)).ne',(Gamma_pos_of_pos (show 0<2*a-2 by linarith)).ne'] <;>ring_nf
 field_simp [K,G,show -1+a≠0 by linarith] <;>ring
 rw [←sub_mul, mul_inv_cancel₀ K]
lemma regC_cont(L a g:ℝ)(ha:3≤a):ContinuousAt (fun p=>regC L a p g) 0:=by
 have H:ContinuousAt (fun p:ℝ=>closedNorm L (2*a-2*p)) 0:=by unfold closedNorm;fun_prop
 unfold regC
 exact (((continuousAt_const (y:=g*L^5)).mul (reg_cont a ha)).mul (continuousAt_const (y:=closedNorm L a))).mul (continuous_sqrt.continuousAt.comp H)
lemma regC_zero{L a g:ℝ}(hL:0<L)(ha:3≤a):regC L a 0 g=g*overlap L a (2*a):=by
 rw [regC,reg_zero a ha,actual_overlap hL ha (by linarith:2≤2*a)]
 simp only [mul_zero,sub_zero]
 unfold closedNorm
 rw [actual_norm_factor hL (by linarith:2≤a),actual_norm_factor hL (by linarith:2≤2*a)]
 rw [show a+2*a/2-2=2*a-2 by ring,show a+2*a/2-1=2*a-1 by ring]
 field_simp [show 2*a-2≠0 by linarith,show 2*a-1≠0 by linarith] <;>ring

theorem genuine_resonance_residue{L a g:ℝ}(hL:0<L)(ha:3≤a):
 Tendsto (fun p=>2*p*movingC L a p g) (𝓝[>] 0) (𝓝 (sqrt 2*V L a (2*a) g)):=by
 have H:=(regC_cont L a g ha).tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
 rw [regC_zero hL ha,←actual_transition] at H
 apply H.congr'
 filter_upwards [self_mem_nhdsWithin] with p hp
 change regC L a p g=2*p*movingC L a p g
 unfold regC movingC
 rw [←gamma_scaled a p hp];ring
#print axioms actual_unit_positions
#print axioms genuine_resonance_residue
end AdS5CFT4.Protected.GlobalResonantCubic
