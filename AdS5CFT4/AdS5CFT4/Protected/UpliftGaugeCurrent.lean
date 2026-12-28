import AdS5CFT4.Protected.UpliftBianchiPullback
/-! # The independent zero-gauge consistency condition on a two-angular S⁵ sheet
The original electric magnetic-current one-form is (T⁻¹*dT)ᵢⱼ µʲdµⁱ.
Its *angular* curl is probed on genuine great two-spheres; separate angular
coordinates test all antisymmetric components. Thus a radial noncommuting
scalar curve cannot generally be embedded with all vector fields zero. -/
noncomputable section
namespace AdS5CFT4.Protected.Uplift
open Matrix BigOperators
def disk (u v w:Vec) (a b:ℝ):Vec:=fun i=>(Real.cos a*u i+Real.sin a*v i)*Real.cos b+Real.sin b*w i
def diskA (u v:Vec) (a b:ℝ):Vec:=fun i=>(-Real.sin a*u i+Real.cos a*v i)*Real.cos b
def diskB (u v w:Vec) (a b:ℝ):Vec:=fun i=>(Real.cos a*u i+Real.sin a*v i)*(-Real.sin b)+Real.cos b*w i
lemma disk_A (u v w:Vec) (a b:ℝ) (i:Axis):HasDerivAt (fun x=>disk u v w x b i) (diskA u v a b i) a:=by
  have f:=(((Real.hasDerivAt_cos a).mul_const (u i)).add ((Real.hasDerivAt_sin a).mul_const (v i))).mul_const (Real.cos b)
  simpa [disk,diskA] using f.add_const (Real.sin b*w i)
lemma disk_B (u v w:Vec) (a b:ℝ) (i:Axis):HasDerivAt (fun x=>disk u v w a x i) (diskB u v w a b i) b:=by
  exact (((Real.hasDerivAt_cos b).const_mul _).add ((Real.hasDerivAt_sin b).mul_const _))
lemma disk_mixed_A (u v:Vec) (i:Axis):HasDerivAt (fun s=>diskA u v 0 s i) 0 0:=by
  simpa [diskA] using (Real.hasDerivAt_cos 0).const_mul (v i)
lemma disk_mixed_B (u v w:Vec) (i:Axis):HasDerivAt (fun s=>diskB u v w s 0 i) 0 0:=by
  simpa [diskB] using (hasDerivAt_const (0:ℝ) (w i))
def frame (u v w:Vec):Prop:=isSphere u ∧ isSphere v ∧ isSphere w ∧
  dot u v=0 ∧ dot u w=0 ∧ dot v w=0
lemma disk_on_sphere (u v w:Vec) (h:frame u v w) (a b:ℝ):isSphere (disk u v w a b):=by
  rcases h with ⟨U,V,W,UV,UW,VW⟩
  let q:=Real.cos a • u+Real.sin a • v
  have L:disk u v w a b=Real.cos b • q+Real.sin b • w:=by ext i;unfold disk q;dsimp;ring
  have qn:dot q q=1:=by
    unfold q;rw [dot_left,dot_right,dot_right,U,V,UV,dot_sym v u,UV]
    nlinarith [Real.sin_sq_add_cos_sq a]
  have qo:dot q w=0:=by unfold q;rw [dot_left,UW,VW];ring
  rw [isSphere,L,dot_left, dot_right (Real.cos b) (Real.sin b) q w q, dot_right (Real.cos b) (Real.sin b) q w w,qn,W,qo,dot_sym w q,qo]
  nlinarith [Real.sin_sq_add_cos_sq b]
def currentA (B:Mat) (u v w:Vec) (a b:ℝ):ℝ:=read B (diskA u v a b) (disk u v w a b)
def currentB (B:Mat) (u v w:Vec) (a b:ℝ):ℝ:=read B (diskB u v w a b) (disk u v w a b)
def angularCurl (B:Mat) (u v w:Vec):ℝ:=
  deriv (fun a=>currentB B u v w a 0) 0-deriv (fun b=>currentA B u v w 0 b) 0
lemma disk_orig (u v w:Vec):disk u v w 0 0=u ∧ diskA u v 0 0=v ∧ diskB u v w 0 0=w:=by
  refine ⟨funext ?_,funext ?_,funext ?_⟩ <;> intro i <;> simp [disk,diskA,diskB]
theorem curl_source (B:Mat) (u v w:Vec):
    angularCurl B u v w=read B w v-read B v w:=by
  obtain ⟨a,b,c⟩:=disk_orig u v w
  have H:=read_curve B (fun x=>disk u v w x 0) (fun x=>diskB u v w x 0) v (0:Vec) 0
    (fun i=>by simpa only [b] using disk_A u v w 0 0 i) (disk_mixed_B u v w)
  have K:=read_curve B (fun x=>disk u v w 0 x) (fun x=>diskA u v 0 x) w (0:Vec) 0
    (fun i=>by simpa only [c] using disk_B u v w 0 0 i) (disk_mixed_A u v)
  unfold angularCurl currentB currentA;rw [H.deriv,K.deriv];simp [a,b,c,read,dot]
lemma axis_frame (i j k:Axis) (a:i≠j) (b:i≠k) (c:j≠k):frame (axis k) (axis i) (axis j):=by
  unfold frame isSphere;simp only [dot_axis_l];simp [axis,Pi.single_apply,a,b,c,Ne.symm b,Ne.symm c]
/-- In particular this is not an A=0 consistent truncation for arbitrary
noncommuting radial motion, even when its scalar (5,1) equation is imposed. -/
theorem angular_gauge_iff (B:Mat):
    (∀ u v w,frame u v w→angularCurl B u v w=0) ↔ B.IsSymm:=by
  constructor
  · intro h;ext i j;change B j i=B i j;by_cases e:i=j
    · rw [e]
    obtain ⟨k,ik,jk⟩:∃ k:Axis,i≠k ∧ j≠k:=by fin_cases i <;> fin_cases j <;> decide
    have f:=h _ _ _ (axis_frame i j k e ik jk)
    rw [curl_source,read_axis,read_axis,sub_eq_zero] at f;exact f
  · intro h u v w _;rw [curl_source,read_symm h w v,sub_self]
/-- Invertibility and symmetric T,T' turn the original antisymmetric RR
source into the unambiguous commutator [T,T']=0; no rotated-gauge vector
field is silently set to zero. -/
theorem no_gauge_iff_commute {T P:Mat} (h:T.IsSymm) (p:P.IsSymm) (v:IsUnit T.det):
    (∀ u a b,frame u a b→angularCurl (T⁻¹*P) u a b=0) ↔ Commute T P:=by
  rw [angular_gauge_iff];unfold Matrix.IsSymm at h p ⊢
  rw [transpose_mul,Matrix.transpose_nonsing_inv,h,p];constructor
  · intro q
    show T*P=P*T
    calc T*P=(T*P)*(T⁻¹*T):=by rw [Matrix.nonsing_inv_mul T v,mul_one]
         _=T*(P*T⁻¹)*T:=by simp only [Matrix.mul_assoc]
         _=T*(T⁻¹*P)*T:=by rw [q]
         _=P*T:=by rw [←Matrix.mul_assoc T T⁻¹,Matrix.mul_nonsing_inv T v,one_mul]
  · intro q
    calc P*T⁻¹=(T⁻¹*T)*P*T⁻¹:=by rw [Matrix.nonsing_inv_mul T v,one_mul]
         _=T⁻¹*(T*P)*T⁻¹:=by simp only [Matrix.mul_assoc]
         _=T⁻¹*(P*T)*T⁻¹:=by rw [q.eq]
         _=T⁻¹*P:=by rw [←Matrix.mul_assoc T⁻¹ P,Matrix.mul_assoc (T⁻¹*P) T, Matrix.mul_nonsing_inv T v,mul_one]
end AdS5CFT4.Protected.Uplift
#print axioms AdS5CFT4.Protected.Uplift.angular_gauge_iff
#print axioms AdS5CFT4.Protected.Uplift.no_gauge_iff_commute
