import AdS5CFT4.Protected.RS5KernelJet
import AdS5CFT4.Protected.RS5EuclideanConnection

/-! Complete vector-index correction for the mL=3/2 massless
mode. h is the scalar factor z^{7/2}/Q^4; the derivative row
h(7δ_b0/(2z)−8X_b/Q) is obtained from actual real derivatives
separately. No boundary divergence restriction on the source is used. -/
noncomputable section
namespace AdS5CFT4.Protected.RS5
open AdS5CFT4.SUSY.SchurKK Matrix Finset
open scoped BigOperators
def B(X:I→ℂ)(h:ℂ)(w:VS):VS:=fun a=>h • (S X *ᵥinvVector X w a)
def dh(X:I→ℂ)(h:ℂ)(b:I):ℂ:=h*(7*de b 0/(2*X 0)-8*X b/Q X)
def ordinary(X:I→ℂ)(h:ℂ)(w:VS):Jet:=fun b a=>
  dh X h b • (S X *ᵥinvVector X w a)+h • (Γ b *ᵥinvVector X w a)+h • (S X *ᵥdF X w b a)
lemma true_B_trace(X:I→ℂ)(h:ℂ)(w:VS)(hQ:Q X≠0)(hT:traceSpin w=0):traceSpin (B X h w)=0:=by
  unfold traceSpin B
  simp_rw [Matrix.mulVec_smul,←smul_sum]
  rw [show (∑a:I,Γ a *ᵥ(S X *ᵥinvVector X w a))=traceSpin (fun a=>S X *ᵥinvVector X w a) from rfl,inversion_trace_zero X w hQ hT,smul_zero]
lemma B_radial(X:I→ℂ)(h:ℂ)(w:VS)(h0:w 0=0):B X h w 0=(h*(-2*X 0/Q X)) • (S X *ᵥdotSource X w):=by rw [B,radial_inv X w h0,Matrix.mulVec_smul,smul_smul]
lemma dh_dot(X:I→ℂ)(h:ℂ)(w:VS)(h0:w 0=0)(hZ:X 0≠0)(hQ:Q X≠0):
    (∑b:I,dh X h b • invVector X w b)=(h/Q X) • dotSource X w:=by
  unfold dh
  simp_rw [mul_sub,sub_smul,sum_sub_distrib]
  have E:(∑b:I,(h*(7*de b 0/(2*X 0))) • invVector X w b)=
      (h*(7/(2*X 0))) • invVector X w 0:=by
    rw [sum_eq_single 0]
    · simp [de]
    · intro b hb H;simp [de,H]
    · simp
  have F:(∑b:I,(h*(8*X b/Q X)) • invVector X w b)=
      (8*h/Q X) • dotSource X (invVector X w):=by
    simp_rw [show ∀b:I,h*(8*X b/Q X)=(8*h/Q X)*X b from fun b=>by ring,←smul_smul,←smul_sum]
    rfl
  rw [E,F,radial_inv X w h0,dot_inv X w hQ,smul_smul,smul_neg]
  have E':h*(7/(2*X 0))*(-2*X 0/Q X)= -7*h/Q X:=by field_simp [hZ,hQ] <;>ring
  rw [E'];module
lemma ordinary_div(X:I→ℂ)(h:ℂ)(w:VS)(h0:w 0=0)(hT:traceSpin w=0)(hZ:X 0≠0)(hQ:Q X≠0):
    divergence (ordinary X h w)=(9/(2*X 0)) • B X h w 0:=by
  unfold divergence ordinary
  simp_rw [sum_add_distrib,←smul_sum,←Matrix.mulVec_smul,←Matrix.mulVec_sum]
  rw [dh_dot X h w h0 hZ hQ,Matrix.mulVec_smul,show (∑b:I,Γ b *ᵥinvVector X w b)=traceSpin (invVector X w) from rfl,
    gamma_dot_inv X w hT,show (∑b:I,dF X w b b)=divergence (dF X w) from rfl,dF_div X w hQ,Matrix.mulVec_smul]
  rw [B_radial X h w h0]
  simp_rw [smul_smul]
  have E:(9/(2*X 0))*(h*(-2*X 0/Q X))= -9*h/Q X:=by field_simp [hZ,hQ] <;>ring
  rw [E];module
lemma dh_cliff(X:I→ℂ)(h:ℂ)(v:V):
    (∑b:I,Γ b *ᵥ(dh X h b • v))=
       (h*7/(2*X 0)) • (Γ 0 *ᵥv)-(8*h/Q X) • (S X *ᵥv):=by
  unfold dh
  simp_rw [Matrix.mulVec_smul,mul_sub,sub_smul,sum_sub_distrib]
  have E:(∑b:I,(h*(7*de b 0/(2*X 0))) • (Γ b *ᵥv))=(h*7/(2*X 0)) • (Γ 0 *ᵥv):=by
    rw [sum_eq_single 0]
    · simp [de];congr 1;ring
    · intro b hb H;simp [de,H]
    · simp
  have F:(∑b:I,(h*(8*X b/Q X)) • (Γ b *ᵥv))=(8*h/Q X) • (S X *ᵥv):=by
    rw [slash_apply]
    simp_rw [show ∀b:I,h*(8*X b/Q X)=(8*h/Q X)*X b from fun b=>by ring,←smul_smul,←smul_sum]
  rw [E,F]
lemma ordinary_dirac(X:I→ℂ)(h:ℂ)(w:VS)(hT:traceSpin w=0)(hQ:Q X≠0)(a:I):
    diracVector (ordinary X h w) a=(h*7/(2*X 0)) • (Γ 0 *ᵥ(S X *ᵥinvVector X w a))-
       (3*h) • invVector X w a+(-2*h/Q X) • (Γ a *ᵥ(S X *ᵥdotSource X w)):=by
  unfold diracVector ordinary
  simp_rw [Matrix.mulVec_add,sum_add_distrib]
  rw [dh_cliff]
  simp_rw [Matrix.mulVec_smul,←smul_sum]
  rw [full_slash_dF X w hQ hT a,slash_square_apply]
  have E:(∑b:I,Γ b *ᵥ(Γ b *ᵥinvVector X w a))=(5:ℂ) • invVector X w a:=by
    simp_rw [Matrix.mulVec_mulVec,gamma_square,Matrix.one_mulVec]
    simp [←Nat.cast_smul_eq_nsmul ℂ]
  rw [E];simp_rw [smul_smul]
  rw [div_mul_cancel₀ _ hQ];module
lemma ordinary_massive_row(X:I→ℂ)(h:ℂ)(w:VS)(hT:traceSpin w=0)(h0:w 0=0)(hC:∀b:I,Γ 0 *ᵥw b= -w b)
    (hZ:X 0≠0)(hQ:Q X≠0)(a:I):
    X 0 • diracVector (ordinary X h w) a-(2:ℂ) • (Γ 0 *ᵥB X h w a)-Γ a *ᵥB X h w 0-(3/2:ℂ) • B X h w a=0:=by
  rw [ordinary_dirac X h w hT hQ a,B_radial X h w h0]
  unfold B
  simp only [Matrix.mulVec_smul,smul_sub,smul_add,smul_smul]
  have E:X 0*(h*7/(2*X 0))=h*7/2:=by field_simp [hZ] <;>ring
  have F:X 0*(-2*h/Q X)=h*(-2*X 0/Q X):=by ring
  rw [E,F]
  have P:Γ 0 *ᵥ(S X *ᵥinvVector X w a)=(2*X 0) • invVector X w a+S X *ᵥinvVector X w a:=by
    rw [slash_move,inversion_radial_chirality X w hC,Matrix.mulVec_neg,sub_neg_eq_add]
  rw [P]
  simp only [smul_add,smul_smul]
  module
#print axioms ordinary_div
#print axioms ordinary_massive_row
end AdS5CFT4.Protected.RS5
