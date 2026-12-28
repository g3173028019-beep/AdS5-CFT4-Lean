import AdS5CFT4.Protected.UnequalMixedPosition

/-! All marked original exchange profiles have an absolutely
integrable *measured* real Mellin transform on the common strip.
This proves that the finite linear combination of their actual
position integrals really has the checked vector/tensor numerator,
not just a formal application of a transform rule. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.Contact.Four.Unequal.Mixed
open Real MeasureTheory Set Filter Mellin
open AdS5CFT4.Protected.Witten.Contact.Four.Unequal

def weighted(b:RealStrip)(f:ℝ→ℝ→ℝ)(uv:Pair):ℝ:=uv.1^(b.s-1)*uv.2^(b.t-1)*f uv.1 uv.2
lemma weighted_profile_L1(b:RealStrip):Integrable (weighted b (profile b.w)) pairs:=by
 have H:Integrable (fun uv=>∫a,weightsU b a uv ∂triples) pairs:=(actual_weight_L1 b).integral_prod_right
 apply H.congr
 exact Eventually.of_forall fun uv=>by unfold weighted profile weightsU;dsimp only;rw [integral_const_mul]

lemma weighted_mark_shift(b:RealStrip)(e:Edge)(f:ℝ→ℝ→ℝ):
 weighted b (fun U V=>bias e U V*f U V)=ᵐ[pairs] weighted (rise b e) f:=by
 filter_upwards [uvPositive] with uv h
 obtain ⟨hU,hV⟩:=h
 unfold weighted bias
 change uv.1^(b.s-1)*uv.2^(b.t-1)*(uv.1^(e.mark .be)*uv.2^(e.mark .ae)*f uv.1 uv.2)=
  uv.1^(riseS b e-1)*uv.2^(riseT b e-1)*f uv.1 uv.2
 unfold riseS riseT
 rw [show b.s+e.mark .be-1=(b.s-1)+e.mark .be by ring,show b.t+e.mark .ae-1=(b.t-1)+e.mark .ae by ring,rpow_add hU,rpow_add hV];ring

lemma weighted_mark_L1(b:RealStrip)(e:Edge):Integrable (weighted b (markedProfile b.w e)) pairs:=
 (weighted_profile_L1 (rise b e)).congr (weighted_mark_shift b e (profile (raised b.w e))).symm
lemma weighted_double_L1(b:RealStrip)(e1 e2:Edge):Integrable (weighted b (doubleProfile b.w e1 e2)) pairs:=
 (weighted_mark_L1 (rise b e1) e2).congr (weighted_mark_shift b e1 (markedProfile (raised b.w e1) e2)).symm

def singleWeight(q:PhysicalStrip)(i:Edge):Pair→ℝ:=weighted (baseStrip q) (singleProfile q.n i)
def doubleWeight(q:PhysicalStrip)(i j:Edge):Pair→ℝ:=weighted (baseStrip q) (twoProfile q.n i j)
lemma singleWeight_L1(q:PhysicalStrip)(i:Edge):Integrable (singleWeight q i) pairs:=by
 apply ((weighted_mark_L1 (baseStrip q) i).const_mul (amplitudeScale (raised (baseWeights q.n) i))).congr
 exact Eventually.of_forall fun uv=>by unfold singleWeight singleProfile weighted;change _=uv.1^((baseStrip q).s-1)*uv.2^((baseStrip q).t-1)*_;simp only [show (baseStrip q).w=baseWeights q.n from rfl];ring
lemma doubleWeight_L1(q:PhysicalStrip)(i j:Edge):Integrable (doubleWeight q i j) pairs:=by
 apply ((weighted_double_L1 (baseStrip q) i j).const_mul (amplitudeScale (raised (raised (baseWeights q.n) i) j))).congr
 exact Eventually.of_forall fun uv=>by unfold doubleWeight twoProfile weighted;change _=uv.1^((baseStrip q).s-1)*uv.2^((baseStrip q).t-1)*_;simp only [show (baseStrip q).w=baseWeights q.n from rfl];ring

def fullGamma(q:PhysicalStrip):ℝ:=gammaSix (rise (baseStrip q) .ab)
lemma fullGamma_pos(q:PhysicalStrip):0<fullGamma q:=gammaSix_pos _
lemma singleWeight_transform(q:PhysicalStrip)(i:Edge):
 (∫uv,singleWeight q i uv ∂pairs)=fullGamma q*relSingle (baseStrip q) i:=by
 unfold singleWeight singleProfile weighted fullGamma relSingle markedTransform
 rw [show (fun uv:Pair=>uv.1^((baseStrip q).s-1)*uv.2^((baseStrip q).t-1)*
   (amplitudeScale (raised (baseWeights q.n) i)*markedProfile (baseWeights q.n) i uv.1 uv.2))=
   (fun uv=>amplitudeScale (raised (baseWeights q.n) i)*(uv.1^((baseStrip q).s-1)*uv.2^((baseStrip q).t-1)*markedProfile (baseWeights q.n) i uv.1 uv.2)) by ext uv;ring,integral_const_mul]
 change _=fullGamma q*(_/fullGamma q)
 field_simp [(fullGamma_pos q).ne']
 rfl
lemma doubleWeight_transform(q:PhysicalStrip)(i j:Edge):
 (∫uv,doubleWeight q i j uv ∂pairs)=fullGamma q*relDouble (baseStrip q) i j:=by
 unfold doubleWeight twoProfile weighted fullGamma relDouble doubleTransform
 rw [show (fun uv:Pair=>uv.1^((baseStrip q).s-1)*uv.2^((baseStrip q).t-1)*
   (amplitudeScale (raised (raised (baseWeights q.n) i) j)*doubleProfile (baseWeights q.n) i j uv.1 uv.2))=
   (fun uv=>amplitudeScale (raised (raised (baseWeights q.n) i) j)*(uv.1^((baseStrip q).s-1)*uv.2^((baseStrip q).t-1)*doubleProfile (baseWeights q.n) i j uv.1 uv.2)) by ext uv;ring,integral_const_mul]
 change _=fullGamma q*(_/fullGamma q)
 field_simp [(fullGamma_pos q).ne']
 rfl

def vecFun(q:PhysicalStrip)(uv:Pair):ℝ:=1/q.p*(-2*singleWeight q .ac uv+q.p*singleWeight q .ae uv+2*singleWeight q .bc uv-q.p*singleWeight q .be uv)
def tenFun(q:PhysicalStrip)(uv:Pair):ℝ:= -32*q.p^2/((q.p+1)*(q.p+2))*(doubleWeight q .bc .be uv-doubleWeight q .bc .ae uv-
 doubleWeight q .ac .be uv+doubleWeight q .ac .ae uv+doubleWeight q .ab .ce uv)
lemma vecFun_actual(q:PhysicalStrip)(uv:Pair):weighted (baseStrip q) (vectorProfile q.n) uv=vecFun q uv:=by
 unfold vectorProfile vecFun singleWeight PhysicalStrip.p weighted;ring
lemma tenFun_actual(q:PhysicalStrip)(uv:Pair):weighted (baseStrip q) (tensorProfile q.n) uv=tenFun q uv:=by
 unfold tensorProfile tenFun doubleWeight PhysicalStrip.p weighted
 ring
theorem actual_vector_transform(q:PhysicalStrip):
 Integrable (weighted (baseStrip q) (vectorProfile q.n)) pairs ∧
 (∫uv,weighted (baseStrip q) (vectorProfile q.n) uv ∂pairs)=fullGamma q*vectorReal q:=by
 have A:= (singleWeight_L1 q .ac).const_mul (-2);have B:=(singleWeight_L1 q .ae).const_mul q.p
 have C:=(singleWeight_L1 q .bc).const_mul 2;have D:=(singleWeight_L1 q .be).const_mul q.p
 have E:=(((A.add B).add C).sub D).const_mul (1/q.p)
 constructor
 · exact E.congr (Eventually.of_forall fun uv=>(vecFun_actual q uv).symm)
 · simp_rw [vecFun_actual];unfold vecFun
   rw [integral_const_mul]
   have J1:=integral_sub ((A.add B).add C) D;have J2:=integral_add (A.add B) C;have J3:=integral_add A B
   simp only [Pi.add_apply,Pi.sub_apply] at J1 J2 J3
   rw [J1,J2,J3]
   simp only [integral_const_mul,singleWeight_transform]
   unfold vectorReal;ring

theorem actual_tensor_transform(q:PhysicalStrip):
 Integrable (weighted (baseStrip q) (tensorProfile q.n)) pairs ∧
 (∫uv,weighted (baseStrip q) (tensorProfile q.n) uv ∂pairs)=fullGamma q*tensorReal q:=by
 have A:=doubleWeight_L1 q .bc .be;have B:=doubleWeight_L1 q .bc .ae;have C:=doubleWeight_L1 q .ac .be
 have D:=doubleWeight_L1 q .ac .ae;have E:=doubleWeight_L1 q .ab .ce
 have F:=((((A.sub B).sub C).add D).add E).const_mul (-32*q.p^2/((q.p+1)*(q.p+2)))
 constructor
 · exact F.congr (Eventually.of_forall fun uv=>(tenFun_actual q uv).symm)
 · simp_rw [tenFun_actual];unfold tenFun
   rw [integral_const_mul]
   have J1:=integral_add (((A.sub B).sub C).add D) E;have J2:=integral_add ((A.sub B).sub C) D
   have J3:=integral_sub (A.sub B) C;have J4:=integral_sub A B
   simp only [Pi.add_apply,Pi.sub_apply] at J1 J2 J3 J4
   rw [J1,J2,J3,J4]
   simp only [doubleWeight_transform];unfold tensorReal;ring
#print axioms actual_vector_transform
#print axioms actual_tensor_transform
end AdS5CFT4.Protected.Witten.Contact.Four.Unequal.Mixed
