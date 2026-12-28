import AdS5CFT4.Protected.BFExchangeSchwinger
import AdS5CFT4.Protected.ProjectiveFourD

/-! # The BF exchange D_{2121} with its physical projective parameter measure
The literal four-variable Gaussian has only two first powers (t₁,t₃).
Its scale integration is Γ(3), not the contact Γ(4); the remaining kernel
is u₃/Q³. Both the radial and Schwinger integrals are absolutely convergent. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.BFExchange
open Real MeasureTheory Set Filter Contact Four
def radialM (s z:ℝ):=z*exp (-s*z^2)
def schM (a b c e:E4) (t:Params):=t.1.1*t.2.1/(T t)^3*exp (-(pairsQ t a b c e/T t))

lemma radialM_int {s:ℝ} (hs:0<s) : (∫ z,radialM s z ∂rayMeasure)=1/(2*s) := by
  have h:=radialS_int (d:=3/2) (by norm_num) hs
  norm_num [radialS,radialM,Real.rpow_neg_one] at h ⊢
  exact h.trans (by ring)

lemma mixed_params {t:Params} (ht:active t) (a b c e:E4) :
    (∫ P,mixedJ a b c e P t ∂halfSpace 4)=π^2/2*schM a b c e t := by
  let L:=t.1.1*t.2.1*exp (-(pairsQ t a b c e/T t))
  have eq (P:Point 4):mixedJ a b c e P t=L*(radialM (T t) P.1*flatS (T t) (bary t a b c e) P.2) := by
    have m:=variance t ht P.2 a b c e;rw [dist_eq_norm P.2 (bary t a b c e)] at m
    have ee: -(den P a*t.1.1) + -(den P b*t.1.2) + -(den P c*t.2.1) + -(den P e*t.2.2) =
        -(pairsQ t a b c e/T t)+ -(T t)*P.1^2 + -(T t)*‖P.2-bary t a b c e‖^2 := by
      unfold den;change _= _ + -(t.1.1+t.1.2+t.2.1+t.2.2)*P.1^2 + _;linarith only [m]
    have E:=congrArg Real.exp ee;simp only [exp_add,neg_mul] at E
    unfold mixedJ pm aux L radialM flatS;norm_num
    linear_combination P.1*t.1.1*t.2.1*E
  simp_rw [eq];rw [integral_const_mul,integral_prod_mul (radialM _) (flatS _ _),radialM_int (T_pos ht),flatS_int (T_pos ht)]
  unfold schM L;field_simp [(T_pos ht).ne'] <;> ring

lemma mS_L1 {a b c e:E4} (h:separated a b c e) : Integrable (schM a b c e) rays := by
  have H:Integrable (fun t=>π^2/2*schM a b c e t) rays:=(mixedJ_integrable h).integral_prod_right.congr
    (rays_active.mono (fun t ht=>mixed_params ht a b c e))
  apply (H.const_mul ((π^2/2)⁻¹)).congr
  filter_upwards with t
  change (π^2/2)⁻¹*(π^2/2*schM a b c e t)=_
  rw [←mul_assoc,inv_mul_cancel₀ (by positivity),one_mul]

lemma exchange_parameters {a b c e:E4} (h:separated a b c e) :
    exchangeDiagram a b c e=π^2/(8*dist b e^2)*∫ t,schM a b c e t ∂rays := by
  have sw:=integral_integral_swap (mixedJ_integrable h)
  rw [integral_congr_ae (Derivative.positive_height.mono (fun _ hz=>mixed_at_bulk a b c e hz)),
    integral_congr_ae (rays_active.mono (fun _ ht=>mixed_params ht a b c e)),integral_const_mul] at sw
  rw [exchange_reduced h,sw];ring

def shapeM (a b c e:E4) (u:Shape):=u.2.1/(projectiveQ a b c e u)^3

lemma scaleM {u:Shape} (hu:u∈cone) {a b c e:E4} (h:separated a b c e) :
    (∫ r,Four.pull (schM a b c e) r u ∂rayMeasure)=2*shapeM a b c e u := by
  let TT:=T (coords 1 u);let QQ:=projectiveQ a b c e u
  have ht:0<TT:=T_pos ⟨zero_lt_one,hu.1,hu.2.1,hu.2.2⟩
  have hq:0<QQ:=projectiveQ_pos h hu
  have point {r:ℝ} (hr:0<r) : Four.pull (schM a b c e) r u=(u.2.1/TT^3)*aux 3 (QQ/TT) r := by
    have hp:T (coords r (r • u))=r*TT := by
      unfold TT T coords;change r+r*u.1+r*u.2.1+r*u.2.2=r*(1+u.1+u.2.1+u.2.2);ring
    have hQ:pairsQ (coords r (r • u)) a b c e=r^2*QQ := by
      unfold QQ projectiveQ pairsQ coords;dsimp;ring
    have X: -(r^2*QQ/(r*TT))= -((QQ/TT)*r) := by field_simp [hr.ne',ht.ne'] <;> ring
    rw [Four.pull,schM,hp,hQ,X,aux];norm_num
    change r^3*(r*(r*u.2.1)/(r*TT)^3*_)=_
    field_simp [hr.ne',ht.ne'] <;> ring
  rw [integral_congr_ae ((ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))).mono (fun _ hr=>point hr)),
    integral_const_mul,aux_int (by norm_num) (div_pos hq ht),shapeM]
  norm_num [Real.Gamma_nat_eq_factorial,rpow_neg_eq_inv_rpow];change _=2*(u.2.1/QQ^3)
  field_simp [ht.ne',hq.ne'] <;> ring

theorem exchange_projective {a b c e:E4} (h:separated a b c e) :
    exchangeDiagram a b c e=π^2/(4*dist b e^2)*∫ u,shapeM a b c e u ∂triples := by
  rw [exchange_parameters h,projective_swap (by unfold schM T pairsQ;fun_prop) (mS_L1 h),
    integral_congr_ae (cone_ae.mono (fun _ hu=>scaleM hu h)),integral_const_mul];ring

end AdS5CFT4.Protected.Witten.BFExchange
#print axioms AdS5CFT4.Protected.Witten.BFExchange.exchange_projective
