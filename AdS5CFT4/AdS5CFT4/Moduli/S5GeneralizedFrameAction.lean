import AdS5CFT4.Gauge.KKNonAbelianFiveFormSlice
noncomputable section
namespace AdS5CFT4.Moduli.S5GeneralizedFrameAction
open Matrix AdS5CFT4.Gauge.KKNonAbelian
open scoped Matrix
lemma dot_shift(y z p:Vec)(t:ℝ):dot (y+t•z) p=dot y p+t*dot z p:=by
 change (y+t•z)⬝ᵥp=_
 rw [add_dotProduct,smul_dotProduct,smul_eq_mul];rfl
lemma gen_shift(u v y z:Vec)(t:ℝ):generator u v (y+t•z)=generator u v y+t•generator u v z:=by
 unfold generator;rw [dot_shift,dot_shift]
 funext i;simp [Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul];ring
lemma actual_gen_jet(u v y z:Vec)(i:I):HasDerivAt (fun t:ℝ=>generator u v (y+t•z) i) (generator u v z i) 0:=by
 simp_rw [gen_shift,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
 simpa only [one_mul,add_comm] using ((hasDerivAt_id' (0:ℝ)).mul_const (generator u v z i)).const_add (generator u v y i)
lemma gen_dot(u v y p:Vec):dot (generator u v y) p=dot y u*dot v p-dot y v*dot u p:=by
 unfold generator;change (dot y u•v-dot y v•u)⬝ᵥp=_
 rw [sub_dotProduct,smul_dotProduct,smul_dotProduct,smul_eq_mul,smul_eq_mul];rfl
/-- Lie bracket of literal linear Killing vector fields, with
 [X,Y]=DY·X−DX·Y, A.6–7 of arXiv:1401.3360. -/
def lieGen(y u v p q:Vec)(i:I):ℝ:=
 deriv (fun t:ℝ=>generator p q (y+t•generator u v y) i) 0-
 deriv (fun t:ℝ=>generator u v (y+t•generator p q y) i) 0
lemma actual_lieGen(y u v p q:Vec)(i:I):lieGen y u v p q i=
 dot v p*generator u q y i-dot u p*generator v q y i-dot v q*generator u p y i+dot u q*generator v p y i:=by
 unfold lieGen;rw [(actual_gen_jet p q y _ i).deriv,(actual_gen_jet u v y _ i).deriv]
 change dot (generator u v y) p*q i-dot (generator u v y) q*p i-(dot (generator p q y) u*v i-dot (generator p q y) v*u i)=_
 simp_rw [gen_dot]
 simp only [generator,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
 rw [dot_comm p u,dot_comm p v,dot_comm q u,dot_comm q v];ring
lemma actual_A7_test:lieGen (cartAxis 0) (cartAxis 0) (cartAxis 1) (cartAxis 1) (cartAxis 2) 2=1:=by
 rw [actual_lieGen];simp only [cart_axis_dot,actual_cart_generator];norm_num [cartAxis]
/-- The actual form map is SO6-equivariant: ambient determinant
 of rotated rows equals original det times det O. -/
lemma det_rotate(O:Mat)(w:I→Vec):det6 (fun i=>action O (w i))=det6 w*O.det:=by
 have M:Matrix.of (fun i=>action O (w i))=Matrix.of w*Oᵀ:=by
  ext i j;simp [action,Matrix.mul_apply,Matrix.mulVec,dotProduct,Matrix.of_apply,mul_comm]
 unfold det6;rw [M,Matrix.det_mul,Matrix.det_transpose]
lemma actual_sigma_covariant(O:Mat)(hd:O.det=1)(u v y a b c:Vec):
 omega3 (action O u) (action O v) (action O y) (action O a) (action O b) (action O c)=omega3 u v y a b c:=by
 have E:(fun i:I=>action O (![u,v,y,a,b,c] i))=![action O u,action O v,action O y,action O a,action O b,action O c]:=by funext i;fin_cases i <;>rfl
 unfold omega3;rw [←E,det_rotate,hd,mul_one]
lemma actual_vol_covariant(O:Mat)(hd:O.det=1)(y a b c d e:Vec):
 omega5 (action O y) (action O a) (action O b) (action O c) (action O d) (action O e)=omega5 y a b c d e:=by
 have E:(fun i:I=>action O (![y,a,b,c,d,e] i))=![action O y,action O a,action O b,action O c,action O d,action O e]:=by funext i;fin_cases i <;>rfl
 unfold omega5;rw [←E,det_rotate,hd,mul_one]
lemma actual_covector_read(O:Mat)(p a:Vec):dot p (action O a)=dot (action Oᵀ p) a:=by
 change p⬝ᵥ(O*ᵥa)=(Oᵀ*ᵥp)⬝ᵥa
 rw [dotProduct_comm (Oᵀ*ᵥp) a,Matrix.dotProduct_transpose_mulVec,dotProduct_comm]
lemma actual_sigma_pullback(O:Mat)(hd:O.det=1)(ho:O*Oᵀ=1)(u v y a b c:Vec):
 omega3 u v (action O y) (action O a) (action O b) (action O c)=omega3 (action Oᵀ u) (action Oᵀ v) y a b c:=by
 have H:=actual_sigma_covariant O hd (action Oᵀ u) (action Oᵀ v) y a b c
 have E(p:Vec):action O (action Oᵀ p)=p:=by rw [←action_mul,ho];simp [action]
 rw [E,E] at H
 exact H
lemma actual_top_pullback(O:Mat)(hd:O.det=1)(p y a b c d e:Vec):
 dot p (action O y)*omega5 (action O y) (action O a) (action O b) (action O c) (action O d) (action O e)=dot (action Oᵀ p) y*omega5 y a b c d e:=by
 rw [actual_covector_read,actual_vol_covariant O hd]
/-- True first jet of the 3-form as its ambient labels move.
 In the actual SO6 pullback the labels move by −S u,−S v
 (the inverse flow), so this reproduces the adjoint action
 in A.9, including its sign. -/
lemma actual_sigma_label_jet(u v p q y a b c:Vec):
 HasDerivAt (fun t:ℝ=>omega3 (u+t•p) (v+t•q) y a b c) (omega3 p v y a b c+omega3 u q y a b c) 0:=by
 have E:(fun t:ℝ=>omega3 (u+t•p) (v+t•q) y a b c)=fun t=>omega3 u v y a b c+t*(omega3 p v y a b c+omega3 u q y a b c)+t^2*omega3 p q y a b c:=by
  funext t;unfold omega3
  rw [det_first_add,det_second_add,det_first_smul,det_second_add,det_second_smul,det_second_smul];ring
 rw [E]
 apply ((((hasDerivAt_id' (0:ℝ)).mul_const (omega3 p v y a b c+omega3 u q y a b c)).const_add (omega3 u v y a b c)).add ((hasDerivAt_pow 2 (0:ℝ)).mul_const (omega3 p q y a b c))).congr_deriv
 norm_num
#print axioms actual_gen_jet
#print axioms actual_lieGen
#print axioms actual_A7_test
#print axioms actual_sigma_covariant
#print axioms actual_sigma_pullback
#print axioms actual_top_pullback
#print axioms actual_sigma_label_jet
end AdS5CFT4.Moduli.S5GeneralizedFrameAction
