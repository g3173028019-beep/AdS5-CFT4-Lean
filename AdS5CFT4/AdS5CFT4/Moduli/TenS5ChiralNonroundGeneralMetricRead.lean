import AdS5CFT4.Moduli.TenS5ChiralNonroundMixedMetric
import AdS5CFT4.Moduli.TenS5ChiralGeneralTTDynamics
noncomputable section
namespace AdS5CFT4.Moduli.ChiralNonroundGeneralMetric
open Matrix Finset AdS5CFT4.Moduli.ChiralTTGeometry
open AdS5CFT4.Moduli.ChiralHermitianGram (AData mag2)
open AdS5CFT4.Moduli.ChiralHermitianHessian (rawS actual_traceS)
open AdS5CFT4.Moduli.ChiralHermitianScalarSource (rA rB actual_unit_radial magCross)
open AdS5CFT4.Moduli.ChiralGeneralTT (actual_inverseRead inverseRead actual_S_tangent)
open AdS5CFT4.Moduli.ChiralTTBackreaction (Krow)
open AdS5CFT4.Moduli.ChiralHolomorphic (Rphys)
open AdS5CFT4.Moduli.ChiralNonroundMixed (dk actual_dk)
open scoped BigOperators Matrix
abbrev M6:=Matrix Axis Axis ℝ
abbrev M5:=Matrix (Fin 5) (Fin 5) ℝ
abbrev Frame:=Matrix Axis (Fin 5) ℝ
def dressedRead(A:AData)(d y:Vec)(i j:Axis):ℝ:=
 (∑k:Axis,∑u:Fin 2,(∑ab:Axis×Axis,dk d y i ab*Rphys A ab (k,u))*(∑ab:Axis×Axis,dk d y j ab*Rphys A ab (k,u)))/2
lemma actual_dressed(A:AData)(d y:Vec)(i j:Axis):dressedRead A d y i j=d i*d j*rawS A (fun c=>d c*y c) i j/2:=by
 have H(l k:Axis)(u:Fin 2):(∑ab:Axis×Axis,dk d y l ab*Rphys A ab (k,u))=d l*(∑ab:Axis×Axis,Krow (fun b=>d b*y b) l ab*Rphys A ab (k,u)):=by simp_rw [actual_dk,mul_assoc,←mul_sum]
 calc _=d i*d j*inverseRead A (fun c=>d c*y c) i j:=by
       unfold dressedRead inverseRead;simp_rw [H]
       let R(l k:Axis)(u:Fin 2):ℝ:=∑ab:Axis×Axis,Krow (fun b=>d b*y b) l ab*Rphys A ab (k,u)
       change (∑k:Axis,∑u:Fin 2,(d i*R i k u)*(d j*R j k u))/2=d i*d j*((∑k:Axis,∑u:Fin 2,R i k u*R j k u)/2)
       have E(k:Axis)(u:Fin 2):(d i*R i k u)*(d j*R j k u)=d i*d j*(R i k u*R j k u):=by ring
       simp_rw [E,←mul_sum];ring
      _=_:=by rw [actual_inverseRead];ring
lemma actual_center_scale(A:AData)(a:ℝ)(n:Vec)(i k:Axis):rA A (fun c=>a*n c) i k=a*rA A n i k∧rB A (fun c=>a*n c) i k=a*rB A n i k:=by
 constructor
 · unfold rA;rw [mul_sum];apply sum_congr rfl;intro c _;ring
 · unfold rB;rw [mul_sum];apply sum_congr rfl;intro c _;ring
lemma actual_shape_scale(A:AData)(a:ℝ)(n:Vec)(i j:Axis):rawS A (fun c=>a*n c) i j=a^2*rawS A n i j:=by
 unfold rawS;simp_rw [(actual_center_scale A a n _ _).1,(actual_center_scale A a n _ _).2,mul_sum]
 apply sum_congr rfl;intro c _;ring
/-- D-normalized tangent inverse shift, because baseline Q=D P_n D,
Δ=a², z=a n. Actual BHS upper coset factor gives rawS/2. -/
lemma actual_normalizedRead(A:AData)(d y n:Vec)(a:ℝ)(an:a≠0)(hd:∀i,d i≠0)(z:∀c,d c*y c=a*n c)(i j:Axis):
 dressedRead A d y i j/(a^2*d i*d j)=rawS A n i j/2:=by
 rw [actual_dressed]
 have E:(fun c=>d c*y c)=fun c=>a*n c:=funext z
 rw [E,actual_shape_scale];field_simp [an,hd i,hd j] <;>ring
def amb(A:AData)(n:Vec):M6:=Matrix.of (rawS A n)
def shape(A:AData)(n:Vec)(U:Frame):M5:=Uᵀ*amb A n*U
lemma actual_trace(A:AData)(n:Vec)(nu:(∑i:Axis,n i^2)=1)(U:Frame)(frame:U*Uᵀ=1-vecMulVec n n):
 (shape A n U).trace=2*mag2 A:=by
 have Z:n ᵥ* amb A n=0:=by funext j;change (∑i:Axis,n i*rawS A n i j)=0;exact actual_S_tangent A n j
 have N:vecMulVec n n*amb A n=0:=by rw [Matrix.vecMulVec_mul,Z];ext i j;simp [Matrix.vecMulVec_apply]
 unfold shape
 rw [Matrix.trace_mul_comm (Uᵀ*amb A n) U,←Matrix.mul_assoc U Uᵀ,frame,Matrix.sub_mul,one_mul,N,sub_zero]
 change (∑i:Axis,rawS A n i i)=_
 rw [actual_traceS,actual_unit_radial A n nu]
/-- Original BHS inverse-volume jet δΔ_B^{2/3}=tr/3. Actual
covariant internal read −shape/2−tr I/3. This tr is the original
relative volume trace; δlog Δ_B=tr/2 is angle-constant. -/
def shiftRead(A:AData)(n:Vec)(U:Frame)(tr:ℝ):M5:=(-1/2:ℝ)•shape A n U-(tr/3)•(1:M5)
def shift(A:AData)(n:Vec)(U:Frame):M5:=(mag2 A/8)•(1:M5)-(1/2:ℝ)•shape A n U
lemma actual_covShift(A:AData)(n:Vec)(nu:(∑i:Axis,n i^2)=1)(U:Frame)(frame:U*Uᵀ=1-vecMulVec n n)(tr:ℝ)(h:tr=(shiftRead A n U tr).trace):
 tr= -3*mag2 A/8 ∧ shiftRead A n U tr=shift A n U ∧ -tr/3=mag2 A/8:=by
 have T:tr= -3*mag2 A/8:=by unfold shiftRead at h;rw [Matrix.trace_sub,Matrix.trace_smul,Matrix.trace_smul,actual_trace A n nu U frame,Matrix.trace_one] at h;norm_num [smul_eq_mul] at h;linarith
 subst tr;refine ⟨rfl,?_,?_⟩
 · unfold shiftRead shift;module
 · ring
#print axioms actual_dressed
#print axioms actual_normalizedRead
#print axioms actual_trace
#print axioms actual_covShift
end AdS5CFT4.Moduli.ChiralNonroundGeneralMetric
