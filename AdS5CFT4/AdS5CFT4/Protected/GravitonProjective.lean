import AdS5CFT4.Protected.GravitonDoubleMarks
/-! # Actual Witten integrals to positive dimensionless distance moments
Both the AdS radial/spatial Gaussian and the Schwinger scale are integrated
with their physical Jacobians. The common scale factor is Γ(5)=24. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.Graviton.Pattern
open Real Set Filter MeasureTheory Contact Four BFExchange
def extra (b e:ℝ):Pattern→ℝ | .ee=>e^2 | .bb=>b^2 | _=>b*e
def tag6 (g:Pattern) (a b c e:E4) (t:Params):=g.coef a b c e*(t.1.1*t.2.1)^2*extra t.1.2 t.2.2 g
def sch (g:Pattern) (a b c e:E4) (t:Params):=g.tag6 a b c e t/(T t)^5*exp (-(pairsQ t a b c e/T t))
def proj (g:Pattern) (a b c e:E4) (u:Shape):=g.tag6 a b c e (coords 1 u)/(projectiveQ a b c e u)^5
lemma bulk_gaussian (g:Pattern) {t:Params} (ht:active t) (a b c e:E4):
    (∫ X,g.opened a b c e X t ∂halfSpace 4)=π^2*g.sch a b c e t:=by
  let s:=T t;let L:=g.tag6 a b c e t*exp (-(pairsQ t a b c e/T t))
  have ht':0<s:=T_pos ht
  have eq (P:Point 4):g.opened a b c e P t=L*(radialS (5/2) s P.1*flatS s (bary t a b c e) P.2):=by
    have vm:=variance t ht P.2 a b c e;rw [dist_eq_norm P.2 (bary t a b c e)] at vm
    have E:=congrArg Real.exp (show -(den P a*t.1.1)+ -(den P b*t.1.2)+ -(den P c*t.2.1)+ -(den P e*t.2.2)=
      -(pairsQ t a b c e/T t)+ -(T t)*P.1^2 + -(T t)*‖P.2-bary t a b c e‖^2 by
      unfold den;change _=_+ -(t.1.1+t.1.2+t.2.1+t.2.2)*P.1^2+_;linarith only [vm])
    simp only [exp_add,neg_mul] at E;unfold opened pairAux aux L radialS flatS s tag6
    cases g <;> norm_num [m,n,extra] <;> first
      | linear_combination (coef _ a b c e*P.1^5*(t.1.1*t.2.1)^2*t.2.2^2)*E
      | linear_combination (coef _ a b c e*P.1^5*(t.1.1*t.2.1)^2*(t.1.2*t.2.2))*E
      | linear_combination (coef _ a b c e*P.1^5*(t.1.1*t.2.1)^2*t.1.2^2)*E
  simp_rw [eq];rw [integral_const_mul,integral_prod_mul (radialS _ _) (flatS _ _),radialS_int (by norm_num) ht',flatS_int ht']
  unfold sch L;norm_num [s,Real.rpow_neg_eq_inv_rpow,Real.Gamma_nat_eq_factorial];field_simp [(T_pos ht).ne'] <;> ring
lemma sch_L1 (g:Pattern) {a b c e:E4} (hs:separated a b c e):
    Integrable (g.sch a b c e) rays:=by
  have I:Integrable (fun t=>π^2*g.sch a b c e t) rays:=(opened_L1 g hs).integral_prod_right.congr (rays_active.mono fun _ ht=>bulk_gaussian g ht a b c e)
  exact (I.const_mul ((π^2)⁻¹)).congr (Eventually.of_forall fun t=>by change (π^2)⁻¹*(π^2*_)=_;rw [←mul_assoc,inv_mul_cancel₀ (by positivity),one_mul])
lemma project_scale (g:Pattern) {u:Shape} (hu:u∈cone) {a b c e:E4} (hs:separated a b c e):
    (∫ r,Four.pull (g.sch a b c e) r u ∂rayMeasure)=24*g.proj a b c e u:=by
  let TT:=T (coords 1 u);let QQ:=projectiveQ a b c e u;let M:=g.tag6 a b c e (coords 1 u)
  have ht:0<TT:=T_pos ⟨zero_lt_one,hu.1,hu.2.1,hu.2.2⟩;have hq:0<QQ:=projectiveQ_pos hs hu
  have eq {r:ℝ} (hr:0<r):Four.pull (g.sch a b c e) r u=(M/TT^5)*aux 5 (QQ/TT) r:=by
    have t:T (coords r (r • u))=r*TT:=by unfold TT T coords;change r+r*u.1+r*u.2.1+r*u.2.2=r*(1+u.1+u.2.1+u.2.2);ring
    have q:pairsQ (coords r (r • u)) a b c e=r^2*QQ:=by unfold QQ projectiveQ pairsQ coords;dsimp;ring
    have w:g.tag6 a b c e (coords r (r • u))=r^6*M:=by cases g <;> simp [tag6,extra,M,coords,smul_eq_mul] <;> ring
    have X: -(r^2*QQ/(r*TT))= -((QQ/TT)*r):=by field_simp [hr.ne',ht.ne'] <;> ring
    rw [Four.pull,sch,w,t,q,X,aux];norm_num;field_simp [hr.ne',ht.ne'] <;> ring
  rw [integral_congr_ae ((ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))).mono fun _ hr=>eq hr),integral_const_mul,aux_int (by norm_num) (div_pos hq ht)]
  norm_num [Real.Gamma_nat_eq_factorial,rpow_neg_eq_inv_rpow];change _=24*(M/QQ^5)
  field_simp [ht.ne',hq.ne'] <;> ring
theorem true_projective (g:Pattern) {a b c e:E4} (hs:separated a b c e):
    (∫ X,g.actual a b c e X ∂halfSpace 4)=(24*π^2/g.dbl)*(∫ u,g.proj a b c e u ∂triples):=by
  have M:Measurable (g.sch a b c e):=by cases g <;> unfold sch tag6 extra T pairsQ <;> fun_prop
  have S:=integral_integral_swap (opened_L1 g hs)
  rw [integral_congr_ae (Derivative.positive_height.mono fun _ hz=>opened_value g a b c e hz),integral_const_mul,
    integral_congr_ae (rays_active.mono fun _ ht=>bulk_gaussian g ht a b c e),integral_const_mul,projective_swap M (sch_L1 g hs),
    integral_congr_ae (cone_ae.mono fun _ hu=>project_scale g hu hs),integral_const_mul] at S
  have hd : g.dbl≠0:=by cases g <;> norm_num [dbl]
  field_simp [hd];linear_combination S
end AdS5CFT4.Protected.Witten.Graviton.Pattern
#print axioms AdS5CFT4.Protected.Witten.Graviton.Pattern.true_projective
