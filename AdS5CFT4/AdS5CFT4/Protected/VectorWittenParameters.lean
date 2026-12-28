import AdS5CFT4.Protected.VectorSchwingerMarks
/-! # Gaussian and projective scale for the spin-one current response
The z² moment is 1/T relative to the scalar exchange. The independent positive
projective-scale integral then supplies the third power factor, producing
the momentum fraction 3qᵢⱼtᵢtⱼ/Q of the scalar exchange shape. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.VectorExchange
open Real MeasureTheory Set Filter Contact Four BFExchange
def par (h l:Bool) (a b c e:E4) (t:Params):=tagM h l a b c e t/T t*schM a b c e t

private lemma splitJ {t:Params} (ht:active t) (a b c e:E4) (P:Point 4):
    mixedJ a b c e P t=(t.1.1*t.2.1*exp (-(pairsQ t a b c e/T t)))*
      (radialM (T t) P.1*flatS (T t) (bary t a b c e) P.2):=by
  have m:=variance t ht P.2 a b c e;rw [dist_eq_norm P.2 (bary t a b c e)] at m
  have E:=congrArg Real.exp (show -(den P a*t.1.1)+ -(den P b*t.1.2)+ -(den P c*t.2.1)+ -(den P e*t.2.2)=
      -(pairsQ t a b c e/T t)+ -(T t)*P.1^2 + -(T t)*‖P.2-bary t a b c e‖^2 by
      unfold den;change _=_+ -(t.1.1+t.1.2+t.2.1+t.2.2)*P.1^2+_;linarith only [m])
  simp only [exp_add,neg_mul] at E;unfold mixedJ pm aux radialM flatS;norm_num
  linear_combination P.1*t.1.1*t.2.1*E

lemma mark_par (h l:Bool) {t:Params} (ht:active t) (a b c e:E4):
    (∫ P,insertion h l a b c e P t ∂halfSpace 4)=π^2/2*par h l a b c e t:=by
  let s:=T t;let L:=t.1.1*t.2.1*exp (-(pairsQ t a b c e/T t))
  have S:0<s:=T_pos ht
  have e (P:Point 4):insertion h l a b c e P t=(tagM h l a b c e t*L)*
      (radialS 2 s P.1*flatS s (bary t a b c e) P.2):=by
    rw [factor_tag,splitJ ht];unfold L radialM radialS;norm_num [s];ring
  simp_rw [e];rw [integral_const_mul,integral_prod_mul (radialS _ _) (flatS _ _),radialS_int (by norm_num) S,flatS_int S]
  unfold par schM L;change _=_*(_/s*(t.1.1*t.2.1/s^3*_))
  norm_num [Real.rpow_neg_eq_inv_rpow,Real.Gamma_nat_eq_factorial,s];field_simp [S.ne',(T_pos ht).ne'] <;> ring

lemma parL1 (h l:Bool) {a b c e:E4} (hs:separated a b c e):Integrable (par h l a b c e) rays:=by
  have I:Integrable (fun t=>π^2/2*par h l a b c e t) rays:=(joint_L1 h l hs).integral_prod_right.congr (rays_active.mono fun _ ht=>mark_par h l ht a b c e)
  exact (I.const_mul ((π^2/2)⁻¹)).congr (Eventually.of_forall fun t=>by change (π^2/2)⁻¹*(π^2/2*_)=_;rw [←mul_assoc,inv_mul_cancel₀ (by positivity),one_mul])

def projectMark (h l:Bool) (a b c e:E4) (u:Shape):=
  tagM h l a b c e (coords 1 u)/projectiveQ a b c e u*shapeM a b c e u

lemma par_scale (h l:Bool) {u:Shape} (hu:u∈cone) {a b c e:E4} (hs:separated a b c e):
    (∫ r,Four.pull (par h l a b c e) r u ∂rayMeasure)=6*projectMark h l a b c e u:=by
  let TT:=T (coords 1 u);let QQ:=projectiveQ a b c e u;let M:=tagM h l a b c e (coords 1 u)
  have ht:0<TT:=T_pos ⟨zero_lt_one,hu.1,hu.2.1,hu.2.2⟩
  have hq:0<QQ:=projectiveQ_pos hs hu
  have e {r:ℝ} (hr:0<r):Four.pull (par h l a b c e) r u=(M*u.2.1/TT^4)*aux 4 (QQ/TT) r:=by
    have t:T (coords r (r • u))=r*TT:=by unfold TT T coords;change r+r*u.1+r*u.2.1+r*u.2.2=r*(1+u.1+u.2.1+u.2.2);ring
    have q:pairsQ (coords r (r • u)) a b c e=r^2*QQ:=by unfold QQ projectiveQ pairsQ coords;dsimp;ring
    have w:tagM h l a b c e (coords r (r • u))=r^2*M:=by cases h <;> cases l <;> simp [tagM,choice,M,coords,smul_eq_mul] <;> ring
    have X: -(r^2*QQ/(r*TT))= -((QQ/TT)*r):=by field_simp [hr.ne',ht.ne'] <;> ring
    rw [Four.pull,par,schM,w,t,q,X,aux];norm_num
    change r^3*(r^2*M/(r*TT)*(r*(r*u.2.1)/(r*TT)^3*_))=_
    field_simp [hr.ne',ht.ne'] <;> ring
  rw [integral_congr_ae ((ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))).mono fun _ hr=>e hr),integral_const_mul,aux_int (by norm_num) (div_pos hq ht)]
  norm_num [Real.Gamma_nat_eq_factorial,rpow_neg_eq_inv_rpow];change _=6*(M/QQ*(u.2.1/QQ^3))
  field_simp [ht.ne',hq.ne'] <;> ring

theorem real_projectMark (h l:Bool) {a b c e:E4} (hs:separated a b c e):
    (∫ X,term h l a b c e X ∂halfSpace 4)=(3*π^2/2)*(∫ u,projectMark h l a b c e u ∂triples):=by
  have M:Measurable (par h l a b c e):=by cases h <;> cases l <;> unfold par tagM choice schM T pairsQ <;> fun_prop
  have S:=integral_integral_swap (joint_L1 h l hs)
  rw [integral_congr_ae (Derivative.positive_height.mono fun _ hZ=>insert_at_bulk h l a b c e hZ),integral_const_mul,
    integral_congr_ae (rays_active.mono fun _ ht=>mark_par h l ht a b c e),integral_const_mul,
    projective_swap M (parL1 h l hs),
    integral_congr_ae (cone_ae.mono fun _ hu=>par_scale h l hu hs),integral_const_mul] at S
  linear_combination S/2
end AdS5CFT4.Protected.Witten.VectorExchange
#print axioms AdS5CFT4.Protected.Witten.VectorExchange.real_projectMark
