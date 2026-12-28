import AdS5CFT4.SUSY.RankWallD5RealEquations
/-! Direct algebra of the actual fluxed D5 κ law (4.19) on a
real Poincare seed lift w−iΓ0123 w. P=Γ0123, L=Γ34,
S=Γ89, so Γ012(q Γ3+Γ4)=P(q+L).
K denotes the genuine Majorana conjugation, not coordinatewise
conjugation in a non-real gamma basis. The two real equations
are derived from this κ law; they are not assumed to hold.
-/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.IIBSpin.RankWall

def pLift(P:M32)(w:V32):V32:=w-Complex.I • (P *ᵥ w)
def d5RawK(P L S:M32)(q:ℝ)(v:V32):V32:=
 Complex.I • ((P*(qId q+L)) *ᵥ (S *ᵥ majoranaC v-(q:ℂ) • v))
def d5K(P L S:M32)(q:ℝ)(v:V32):V32:=(qNorm q)⁻¹ • d5RawK P L S q v
lemma conjugate_lift(P:M32)(hP:realOperator P)(w:V32)(hw:majoranaC w=w):
 majoranaC (pLift P w)=w+Complex.I • (P *ᵥ w):=by
 unfold pLift
 rw [sub_eq_add_neg,majoranaC_add,hw,show -(Complex.I • (P *ᵥ w))=(-Complex.I) • (P *ᵥ w) by rw [neg_smul],
  majoranaC_smul,hP,hw,show star (-Complex.I)=Complex.I by simp]
lemma P_conjugates(P L S:M32)(q:ℝ)(hP:P*P= -1)(hPL:P*L= -(L*P))(hPS:P*S=S*P):
 (P*(qId q+L))*(S+qId q)*P= -(rightReal L S q):=by
 have E:P*(qId q+L)=(qId q-L)*P:=by
  unfold qId
  rw [mul_add,sub_mul,hPL,mul_smul_comm,smul_mul_assoc,mul_one,one_mul,sub_eq_add_neg]
 have F:P*(S+qId q)=(S+qId q)*P:=by
  unfold qId;rw [mul_add,add_mul,hPS,mul_smul_comm,smul_mul_assoc,mul_one,one_mul]
 calc
  _=((qId q-L)*P)*(S+qId q)*P:=by rw [E]
  _=(qId q-L)*(P*(S+qId q))*P:=by noncomm_ring
  _=(qId q-L)*((S+qId q)*P)*P:=by rw [F]
  _=((qId q-L)*(S+qId q))*(P*P):=by noncomm_ring
  _=_:=by rw [hP,mul_neg,mul_one,rightReal]

lemma lift_mix(P S:M32)(q:ℝ)(w:V32):
 S *ᵥ (w+Complex.I • (P *ᵥ w))-(q:ℂ) • pLift P w=
 (S-qId q) *ᵥ w+Complex.I • ((S+qId q) *ᵥ (P *ᵥ w)):=by
 simp only [pLift,qId,Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.sub_mulVec,Matrix.add_mulVec,
  Matrix.smul_mulVec,Matrix.one_mulVec,smul_sub,smul_add,smul_smul]
 module

theorem raw_expansion(P L S:M32)(q:ℝ)(hP:P*P= -1)(hPL:P*L= -(L*P))
 (hPS:P*S=S*P)(hPr:realOperator P)(w:V32)(hw:majoranaC w=w):
 d5RawK P L S q (pLift P w)=rightReal L S q *ᵥ w+
 Complex.I • (P *ᵥ (rightImag L S q *ᵥ w)):=by
 unfold d5RawK
 rw [conjugate_lift P hPr w hw,lift_mix P S q w,Matrix.mulVec_add,Matrix.mulVec_smul,
  smul_add,smul_smul,Complex.I_mul_I,neg_one_smul]
 have E:(P*(qId q+L)) *ᵥ ((S-qId q) *ᵥ w)=P *ᵥ (rightImag L S q *ᵥ w):=by
  rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,rightImag,Matrix.mul_assoc]
 have F:(P*(qId q+L)) *ᵥ ((S+qId q) *ᵥ (P *ᵥ w))= -(rightReal L S q *ᵥ w):=by
  rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,P_conjugates P L S q hP hPL hPS,Matrix.neg_mulVec]
 rw [E,F,neg_neg,add_comm]

lemma k_unnorm(P L S:M32)(q:ℝ)(v:V32):
 d5K P L S q v=v↔d5RawK P L S q v=qNorm q • v:=by
 unfold d5K
 constructor
 · intro h
   have E:=congrArg (fun x:V32=>qNorm q • x) h
   simpa only [smul_smul,mul_inv_cancel₀ (qNorm_nonzero q),one_smul] using E
 · intro h;rw [h,smul_smul,inv_mul_cancel₀ (qNorm_nonzero q),one_smul]
lemma qNorm_real(q:ℝ)(v:V32)(h:majoranaC v=v):majoranaC (qNorm q • v)=qNorm q • v:=by
 unfold qNorm
 rw [majoranaC_smul,h,show star ((1+q^2:ℝ):ℂ)=((1+q^2:ℝ):ℂ) by simp]
lemma real_neg(v:V32)(h:majoranaC v=v):majoranaC (-v)= -v:=by
 rw [←neg_one_smul ℂ v,majoranaC_smul,h];simp
lemma P_inj(P:M32)(h:P*P= -1):Function.Injective (fun v:V32=>P *ᵥ v):=by
 intro u v E
 have F:=congrArg (fun x:V32=>P *ᵥ x) E
 rwa [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,h,Matrix.neg_mulVec,Matrix.one_mulVec,
   Matrix.neg_mulVec,Matrix.one_mulVec,neg_inj] at F

theorem kappa_lift_iff(P L S:M32)(q:ℝ)(hP:P*P= -1)(hL:L*L= -1)
 (hPL:P*L= -(L*P))(hPS:P*S=S*P)
 (hPr:realOperator P)(hLr:realOperator L)(hSr:realOperator S)
 (w:V32)(hw:majoranaC w=w):
 d5K P L S q (pLift P w)=pLift P w↔(L*S) *ᵥ w= -w:=by
 rw [k_unnorm,raw_expansion P L S q hP hPL hPS hPr w hw]
 have E:qNorm q • pLift P w=qNorm q • w+Complex.I • (-(qNorm q • (P *ᵥ w))):=by
  unfold pLift;module
 rw [E]
 have a:majoranaC (rightReal L S q *ᵥ w)=rightReal L S q *ᵥ w:=by rw [rightReal_real L S hLr hSr q,hw]
 have b:majoranaC (P *ᵥ (rightImag L S q *ᵥ w))=P *ᵥ (rightImag L S q *ᵥ w):=by
  rw [hPr,rightImag_real L S hLr hSr q,hw]
 have c:majoranaC (P *ᵥ w)=P *ᵥ w:=by rw [hPr,hw]
 rw [real_complex_separate _ _ _ _ a b (qNorm_real q w hw) (real_neg _ (qNorm_real q _ c))]
 have Eq:
   P *ᵥ (rightImag L S q *ᵥ w)= -(qNorm q • (P *ᵥ w))↔
   rightImag L S q *ᵥ w= -(qNorm q • w):=by
  rw [←Matrix.mulVec_smul,←Matrix.mulVec_neg,(P_inj P hP).eq_iff]
 rw [Eq,real_equations_iff L S hL]

#print axioms raw_expansion
#print axioms kappa_lift_iff
end AdS5CFT4.SUSY.IIBSpin.RankWall
