import AdS5CFT4.Moduli.TenS5ChiralNonroundGeneralProjection
noncomputable section
namespace AdS5CFT4.Moduli.ChiralNonroundGeneralProjection
open Matrix Finset AdS5CFT4.Moduli.ChiralTTGeometry
open AdS5CFT4.Moduli.ChiralHermitianGram (AData alpha beta)
open AdS5CFT4.Moduli.ChiralNonroundKinetic (formR formB actual_form_tangent)
open AdS5CFT4.Moduli.ChiralGeneralTT (dataPolar)
open AdS5CFT4.Moduli.ChiralUniversalMixed (mixedPair)
open AdS5CFT4.Moduli.ChiralNonroundGeneralMetric
open scoped BigOperators Matrix
def prR(A:AData)(n:Vec)(U:Frame):M5:=proj U (formR A n)
def prB(A:AData)(n:Vec)(U:Frame):M5:=proj U (formB A n)
def uOf(s n:Vec):Vec:=fun i=>s i*n i
def strainR(A:AData)(s n:Vec)(q:ℝ)(U:Frame):M5:=prR A (uOf s n) U-(2*q)•prR A n U-(tshape (diagonal s) U*prR A n U+prR A n U*tshape (diagonal s) U)
def strainB(A:AData)(s n:Vec)(q:ℝ)(U:Frame):M5:=prB A (uOf s n) U-(2*q)•prB A n U-(tshape (diagonal s) U*prB A n U+prB A n U*tshape (diagonal s) U)
lemma actual_responseR(A B:AData)(s n:Vec)(q:ℝ)(U:Frame)(frame:U*Uᵀ=1-vecMulVec n n):
 proj U (Matrix.of (ChiralNonroundGeneralJet.response (alpha A) (alpha B) s n q))=prR B n U+strainR A s n q U:=by
 obtain ⟨R1,R2⟩:=actual_preserve U n frame (formR A n) (actual_Rsk A n) (actual_form_tangent A n).1
 have H:=actual_response_read (alpha A) (alpha B) s n q
 change (Matrix.of (ChiralNonroundGeneralJet.response (alpha A) (alpha B) s n q):M6)=formR B n+formR A (uOf s n)-(2*q)•formR A n-diagonal s*formR A n-formR A n*diagonal s at H
 rw [H];simp only [proj_sub,proj_add,proj_smul]
 rw [←proj_mul_right U _ _ R1,←proj_mul_left U _ _ R2]
 unfold strainR prR tshape proj;abel
lemma actual_responseB(A B:AData)(s n:Vec)(q:ℝ)(U:Frame)(frame:U*Uᵀ=1-vecMulVec n n):
 proj U (Matrix.of (ChiralNonroundGeneralJet.response (beta A) (beta B) s n q))=prB B n U+strainB A s n q U:=by
 obtain ⟨B1,B2⟩:=actual_preserve U n frame (formB A n) (actual_Bsk A n) (actual_form_tangent A n).2
 have H:=actual_response_read (beta A) (beta B) s n q
 change (Matrix.of (ChiralNonroundGeneralJet.response (beta A) (beta B) s n q):M6)=formB B n+formB A (uOf s n)-(2*q)•formB A n-diagonal s*formB A n-formB A n*diagonal s at H
 rw [H];simp only [proj_sub,proj_add,proj_smul]
 rw [←proj_mul_right U _ _ B1,←proj_mul_left U _ _ B2]
 unfold strainB prB tshape proj;abel
lemma actual_pol_projected(A B:AData)(n:Vec)(U:Frame)(frame:U*Uᵀ=1-vecMulVec n n):
 pol A B n U= -(prR A n U*prR B n U+prR B n U*prR A n U+prB A n U*prB B n U+prB B n U*prB A n U):=by
 obtain ⟨_,Ra⟩:=actual_preserve U n frame (formR A n) (actual_Rsk A n) (actual_form_tangent A n).1
 obtain ⟨_,Rb⟩:=actual_preserve U n frame (formR B n) (actual_Rsk B n) (actual_form_tangent B n).1
 obtain ⟨_,Ba⟩:=actual_preserve U n frame (formB A n) (actual_Bsk A n) (actual_form_tangent A n).2
 obtain ⟨_,Bb⟩:=actual_preserve U n frame (formB B n) (actual_Bsk B n) (actual_form_tangent B n).2
 change proj U (Matrix.of (dataPolar A B n))=_
 rw [actual_polar_ambient];simp only [proj_neg,proj_add]
 rw [←proj_mul_left U (formR A n) (formR B n) Ra,←proj_mul_left U (formR B n) (formR A n) Rb,←proj_mul_left U (formB A n) (formB B n) Ba,←proj_mul_left U (formB B n) (formB A n) Bb]
 rfl
lemma p2_addR(X Y Z:M5):p2 X (Y+Z)=p2 X Y+p2 X Z:=by unfold p2;rw [Matrix.mul_add,Matrix.trace_add];ring
lemma p2_addL(X Y Z:M5):p2 (X+Y) Z=p2 X Z+p2 Y Z:=by unfold p2;rw [Matrix.add_mul,Matrix.trace_add];ring
lemma p2_subR(X Y Z:M5):p2 X (Y-Z)=p2 X Y-p2 X Z:=by unfold p2;rw [Matrix.mul_sub,Matrix.trace_sub];ring
lemma p2_smulR(X Y:M5)(c:ℝ):p2 X (c•Y)=c*p2 X Y:=by unfold p2;rw [Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul];ring
lemma p2_symm(X Y:M5):p2 X Y=p2 Y X:=by unfold p2;rw [Matrix.trace_mul_comm]
lemma actual_pair_shape(s R X:M5):p2 X (s*R+R*s)= -(s*(R*X+X*R)).trace/2:=by
 have E:(X*(s*R)).trace=(s*(R*X)).trace:=by rw [Matrix.trace_mul_comm X (s*R),Matrix.mul_assoc]
 have F:(X*(R*s)).trace=(s*(X*R)).trace:=by rw [←Matrix.mul_assoc,Matrix.trace_mul_comm (X*R) s]
 unfold p2;rw [Matrix.mul_add,Matrix.trace_add,E,F,Matrix.mul_add,Matrix.trace_add]
/-- Original G3 selected external derivative density minus one half
Euclidean 2-form norm (actual ordered trace; skewness from prior true
forms and normalized derivative). The original normal Einstein shear
is minus this quantity. -/
def density(R C:M5):ℝ:= -(p2 R R+p2 C C)/2
def gCross(R C X Y:M5):ℝ:=density (R+X) (C+Y)-density R C-density X Y
lemma actual_cross_density(R C X Y:M5):gCross R C X Y= -p2 R X-p2 C Y:=by
 unfold gCross density;simp only [p2_addR,p2_addL];rw [p2_symm X R,p2_symm Y C];ring
theorem actual_G3_mix(A B:AData)(s n:Vec)(q:ℝ)(U:Frame)(frame:U*Uᵀ=1-vecMulVec n n):
 gCross (prR B n U) (prB B n U) (strainR A s n q U) (strainB A s n q U)=
 -mixedPair A B n (uOf s n)+2*q*mixedPair A B n n+(tshape (diagonal s) U*pol A B n U).trace/2:=by
 have E:=actual_tangent_pair A B n (uOf s n) U frame
 change p2 (prR B n U) (prR A (uOf s n) U)+p2 (prB B n U) (prB A (uOf s n) U)=_ at E
 have H:=actual_tangent_pair A B n n U frame
 change p2 (prR B n U) (prR A n U)+p2 (prB B n U) (prB A n U)=_ at H
 have P:=congrArg (fun M:M5=>(tshape (diagonal s) U*M).trace) (actual_pol_projected A B n U frame)
 simp only [Matrix.mul_neg,Matrix.trace_neg,Matrix.mul_add,Matrix.trace_add] at P
 rw [actual_cross_density];unfold strainR strainB
 simp only [p2_subR,p2_smulR,actual_pair_shape,Matrix.mul_add,Matrix.trace_add]
 linear_combination -E+2*q*H-P/2
#print axioms actual_responseR
#print axioms actual_responseB
#print axioms actual_pol_projected
#print axioms actual_pair_shape
#print axioms actual_cross_density
#print axioms actual_G3_mix
end AdS5CFT4.Moduli.ChiralNonroundGeneralProjection
