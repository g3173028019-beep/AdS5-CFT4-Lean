import AdS5CFT4.Moduli.TenS5ChiralGeneralTTGeometry
import AdS5CFT4.Moduli.TenS5ChiralHolomorphicTau
noncomputable section
namespace AdS5CFT4.Moduli.ChiralGeneralTT
open Finset Matrix AdS5CFT4.Moduli.ChiralTTGeometry
open AdS5CFT4.Moduli.ChiralHermitianGram
open AdS5CFT4.Moduli.ChiralHermitianScalarSource (rA rB actual_unit_radial)
open AdS5CFT4.Moduli.ChiralHermitianHessian (rawS actual_traceS alpha_first alpha_last beta_first beta_last)
open AdS5CFT4.Moduli.ChiralTTBackreaction (Krow K rad actual_Kread tf actual_Ptrace)
open AdS5CFT4.Moduli.ChiralHolomorphic (Rphys)
open scoped BigOperators Matrix
/-- BHS 1506.01385 Eqs3.48,5.24–26: true inverse coset RRᵀ/2
 with original ordered ij Killing row. Entire arbitrary chiral real
 data α,β=*α, previous actual Rphys= (−β,α)/√2. -/
lemma actual_Kalpha(A:AData)(y:Vec)(i k:Axis):
 (∑ab:Axis×Axis,Krow y i ab*Rphys A ab (k,1))=rA A y i k:=by
 have cyc (a b c:Axis):alpha A a b c=alpha A b c a:=by rw [alpha_first A b a c,alpha_last A b c a,neg_neg]
 have H:=actual_Kread (alpha A) (fun a b c=>alpha_last A a c b) cyc y i k
 simp only [Rphys,Krow,show (1:Fin 2)≠0 by decide,if_false]
 rw [Fintype.sum_prod_type];exact H
lemma actual_Kbeta(A:AData)(y:Vec)(i k:Axis):
 (∑ab:Axis×Axis,Krow y i ab*Rphys A ab (k,0))= -rB A y i k:=by
 let U (a b c:Axis):ℝ:= -beta A a b c
 have alt (a b c:Axis):U a b c= -U a c b:=by unfold U;rw [beta_last A a b c];ring
 have cyc (a b c:Axis):U a b c=U b c a:=by unfold U;rw [beta_first A b a c,beta_last A b c a,neg_neg]
 simp only [Rphys,Krow,ite_true]
 rw [Fintype.sum_prod_type]
 change (∑a:Axis,∑b:Axis,K y i a b*(U k a b/Real.sqrt 2))= -rB A y i k
 rw [actual_Kread U alt cyc];unfold rad U rB;simp_rw [mul_neg,sum_neg_distrib]
def inverseRead(A:AData)(y:Vec)(i j:Axis):ℝ:=
 (∑k:Axis,∑u:Fin 2,(∑ab:Axis×Axis,Krow y i ab*Rphys A ab (k,u))*(∑ab:Axis×Axis,Krow y j ab*Rphys A ab (k,u)))/2
theorem actual_inverseRead(A:AData)(y:Vec)(i j:Axis):inverseRead A y i j=rawS A y i j/2:=by
 unfold inverseRead rawS;simp_rw [Fin.sum_univ_two,actual_Kbeta,actual_Kalpha]
 congr 1;apply sum_congr rfl;intro k _;ring
lemma actual_inverseTrace(A:AData)(y:Vec)(hy:(∑a:Axis,y a^2)=1):(∑i:Axis,inverseRead A y i i)=mag2 A:=by
 simp_rw [actual_inverseRead,←sum_div];rw [actual_traceS,actual_unit_radial A y hy];ring
/-- Actual warp determinant trace constraint as earlier Page inverse
 metric jet, general quadratic chiral input. -/
lemma actual_general_warpTrace(A:AData)(y:Vec)(hy:(∑a:Axis,y a^2)=1)(tr:ℝ)(jet:-tr=(5/3)*tr+∑i:Axis,inverseRead A y i i):tr= -3*mag2 A/8:=by
 rw [actual_inverseTrace A y hy] at jet;linarith
abbrev Mat3:=Axis→Axis→ℝ
lemma tf_add(y:Vec)(M N:Mat3)(i j:Axis):tf y (fun a b=>M a b+N a b) i j=tf y M i j+tf y N i j:=by unfold tf;rw [sum_add_distrib];ring
lemma tf_scale(y:Vec)(c:ℝ)(M:Mat3)(i j:Axis):tf y (fun a b=>c*M a b) i j=c*tf y M i j:=by unfold tf;rw [←mul_sum];ring
lemma tf_sum {n:ℕ}(y:Vec)(w:Fin n→ℝ)(M:Fin n→Mat3)(i j:Axis):
 tf y (fun a b=>∑u:Fin n,w u*M u a b) i j=∑u:Fin n,w u*tf y (M u) i j:=by
 unfold tf
 have E:(∑k:Axis,∑u:Fin n,w u*M u k k)=∑u:Fin n,w u*(∑k:Axis,M u k k):=by rw [sum_comm];simp_rw [←mul_sum]
 have F:(∑u:Fin n,w u*((∑k:Axis,M u k k)/5*P y i j))=((∑u:Fin n,w u*(∑k:Axis,M u k k))/5)*P y i j:=by
  calc _=∑u:Fin n,(w u*(∑k:Axis,M u k k)/5)*P y i j:=by apply sum_congr rfl;intro u _;ring
       _=_:=by rw [←sum_mul,←sum_div]
 rw [E];simp_rw [mul_sub,sum_sub_distrib];rw [F]
lemma actual_tf_raw(A:AData)(y:Vec)(hy:(∑a:Axis,y a^2)=1)(i j:Axis):tf y (rawS A y) i j=HT A y i j:=by
 unfold tf HT;rw [actual_traceS,actual_unit_radial A y hy]
lemma actual_tf_P(y:Vec)(hy:(∑a:Axis,y a^2)=1)(i j:Axis):tf y (P y) i j=0:=by unfold tf;rw [actual_Ptrace y hy];ring
def covTT(A:AData)(warp:ℝ)(y:Vec)(i j:Axis):ℝ:= -tf y (fun a b=>inverseRead A y a b+warp*P y a b) i j
theorem actual_covTT(A:AData)(warp:ℝ)(y:Vec)(hy:(∑a:Axis,y a^2)=1)(i j:Axis):covTT A warp y i j= -HT A y i j/2:=by
 unfold covTT
 have E:(fun a b=>inverseRead A y a b+warp*P y a b)=fun a b=>(1/2)*rawS A y a b+warp*P y a b:=by funext a b;rw [actual_inverseRead];ring
 rw [E,tf_add,tf_scale,tf_scale,actual_tf_raw A y hy,actual_tf_P y hy];ring
def dS(B:Fin 5→AData)(sig:Fin 5→ℝ)(y:Vec)(i j:Axis):ℝ:=∑u:Fin 5,sig u*rawS (B u) y i j
def dHT(B:Fin 5→AData)(sig:Fin 5→ℝ)(y:Vec)(i j:Axis):ℝ:=∑u:Fin 5,sig u*HT (B u) y i j
lemma actual_tf_dS(B:Fin 5→AData)(sig:Fin 5→ℝ)(y:Vec)(hy:(∑a:Axis,y a^2)=1)(i j:Axis):tf y (dS B sig y) i j=dHT B sig y i j:=by
 unfold dS dHT;rw [tf_sum];simp_rw [actual_tf_raw _ y hy]
/-- Original IIB stress row: mixed G_{i μk} yields 2dS; internal
 G=3Ω_tan=−3i*ω and standard 5d Euclidean Hodge complement identity
 yields 18(|ω|² P−S). Standard original Einstein A.10 factor 1/4;
 diagonal F5 background cross pure trace or disjoint support at
 selected quadratic fixed-Page chiral jet. Actual general |ω|²=mag2. -/
def matterRaw(A:AData)(B:Fin 5→AData)(sig:Fin 5→ℝ)(tr:ℝ)(y:Vec)(i j:Axis):ℝ:=
 (2*dS B sig y i j+18*(mag2 A*P y i j-rawS A y i j))/4+tr*P y i j
theorem actual_matterTT(A:AData)(B:Fin 5→AData)(sig:Fin 5→ℝ)(tr:ℝ)(y:Vec)(hy:(∑a:Axis,y a^2)=1)(i j:Axis):
 tf y (matterRaw A B sig tr y) i j=(dHT B sig y i j-9*HT A y i j)/2:=by
 have E:matterRaw A B sig tr y=fun a b=>(1/2)*dS B sig y a b+(-9/2)*rawS A y a b+(9/2*mag2 A+tr)*P y a b:=by funext a b;unfold matterRaw;ring
 rw [E];simp_rw [tf_add,tf_scale,actual_tf_dS B sig y hy,actual_tf_raw A y hy,actual_tf_P y hy];ring
#print axioms actual_Kalpha
#print axioms actual_Kbeta
#print axioms actual_inverseRead
#print axioms actual_inverseTrace
#print axioms actual_general_warpTrace
#print axioms actual_covTT
#print axioms actual_matterTT
end AdS5CFT4.Moduli.ChiralGeneralTT
