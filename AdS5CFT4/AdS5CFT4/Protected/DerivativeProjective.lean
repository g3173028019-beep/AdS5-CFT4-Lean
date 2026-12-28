import AdS5CFT4.Protected.DerivativeSchwingerParameters
import AdS5CFT4.Protected.ProjectiveFourD

/-! # Genuine projective first parameter moment of a differentiated contact
The scale integral has Gamma(2Δ+1), rather than Gamma(2Δ): this leaves 2Δ
and the single marked monomial in Q divided by Q itself. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.Contact.Four.Derivative
open Real MeasureTheory Set Filter

def markedShape (d:ℝ) (a b c e:E4) (u:Shape) :=
  (dist b e^2*u.1*u.2.2/projectiveQ a b c e u)*projectiveDensity d a b c e u

lemma weighted_scale {d:ℝ} (hd:1<d) {a b c e:E4} (h:separated a b c e) {u:Shape} (hu:u∈cone) :
    (∫ r,pull (parameterWeight d a b c e) r u ∂rayMeasure)=
      (2*d*Gamma (2*d))*markedShape d a b c e u := by
  let TT:=T (coords 1 u)
  let QQ:=projectiveQ a b c e u
  have hT:0<TT:=T_pos ⟨zero_lt_one,hu.1,hu.2.1,hu.2.2⟩
  have hQ:0<QQ:=projectiveQ_pos h hu
  let K:=lengths d (coords 1 u)*TT^(-2*d)
  have ar : ∀ᵐ r:ℝ ∂rayMeasure,0<r:=ae_restrict_mem measurableSet_Ioi
  have weightPoint {r:ℝ} (hr:0<r) :
      pull (parameterWeight d a b c e) r u=
        (dist b e^2*u.1*u.2.2/TT*K)*(r*aux (2*d) (QQ/TT) r) := by
    have T1:T (coords r (r • u))=r*TT := by
      unfold TT T coords;change r+r*u.1+r*u.2.1+r*u.2.2=r*(1+u.1+u.2.1+u.2.2);ring
    have markR: mark b e (coords r (r • u))=r*(dist b e^2*u.1*u.2.2/TT) := by
      rw [mark,T1];change dist b e^2*(r*u.1)*(r*u.2.2)/(r*TT)=_;field_simp [hT.ne',hr.ne'] <;> ring
    have split : pull (parameterWeight d a b c e) r u=
        mark b e (coords r (r • u))*pull (schwinger d a b c e) r u := by unfold pull parameterWeight;ring
    rw [split,markR,scale_point hr hu];unfold K QQ TT;ring
  rw [integral_congr_ae (ar.mono fun _ hr=>weightPoint hr),integral_const_mul,
    aux_moment (by linarith) (div_pos hQ hT)]
  have base:=integrated_scale hd h hu
  have B : (fun r=>pull (schwinger d a b c e) r u) =ᵐ[rayMeasure] fun r=>K*aux (2*d) (QQ/TT) r :=
    ar.mono (fun _ hr=>scale_point hr hu a b c e)
  rw [integral_congr_ae B,integral_const_mul] at base
  rw [markedShape];change _=(2*d*Gamma (2*d))*(dist b e^2*u.1*u.2.2/QQ*projectiveDensity d a b c e u)
  field_simp [hT.ne',hQ.ne'] <;> linear_combination (dist b e^2*u.1*u.2.2)*base

theorem corr_projective {d:ℝ} (hd:1<d) {a b c e:E4} (h:separated a b c e) :
    (∫ P,corr d a b c e P ∂halfSpace 4)=
    π^2*Gamma (2*d-2)/(2*Gamma d^4)*((2*d-2)/d^2)*(2*d*Gamma (2*d))*
      (∫ u,markedShape d a b c e u ∂triples) := by
  rw [corr_schwinger hd h,projective_swap (by unfold parameterWeight mark schwinger lengths T pairsQ;fun_prop)
    (parameterWeight_integrable hd h),integral_congr_ae (cone_ae.mono (fun _ hu=>weighted_scale hd h hu)),integral_const_mul];ring

end AdS5CFT4.Protected.Witten.Contact.Four.Derivative
#print axioms AdS5CFT4.Protected.Witten.Contact.Four.Derivative.corr_projective
