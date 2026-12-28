import AdS5CFT4.Moduli.TenS5ScalarMixedConstraint
import AdS5CFT4.Moduli.TenS5ChiralUniversalMixedGram
import AdS5CFT4.Gauge.KKScalarFiveFormDifference
noncomputable section
namespace AdS5CFT4.Moduli.ChiralNonroundGeneralRR
open Matrix Finset Real AdS5CFT4.Gauge.KKNonAbelian
open AdS5CFT4.Moduli.ScalarMixedConstraint AdS5CFT4.Moduli.ScalarKineticEinstein
open AdS5CFT4.Moduli.ChiralTTGeometry (Axis)
open AdS5CFT4.Moduli.ChiralHermitianGram (AData)
open AdS5CFT4.Moduli.ChiralUniversalMixed
open scoped BigOperators Matrix
/-- Original BHS 1506.01385v2 Eq5.28, physical F5=4Fhat5. SL2
trace vanishes by det m=1; 4*(−1/6)*(−3/4)=+1/2 multiplying
angular derivative of relative warp ℓ=∂_u log Δ. Genuine smooth mixed
jet, no Cvetič epsilon orientation inference. -/
def rawMag(T P:Mat)(y W:Vec):ℝ:=4*(-1/6:ℝ)*(-3/4:ℝ)*deriv (fun s:ℝ=>relativeWarp T P (y+s•W)) 0
lemma actual_BHSmag(T P:Mat)(hs:Tᵀ=T)(ps:Pᵀ=P)(hn:T.det≠0)(y W:Vec)(hp:0<qWarp T y):
 rawMag T P y W=((tangentQ T y*ᵥrrVec T P y)⬝ᵥW)/qWarp T y:=by
 unfold rawMag
 rw [(actual_relative_jet T P hs ps y W hp).deriv,actual_Q_scalar T P hs hn y hp.ne']
 unfold dEll;rw [sub_dotProduct,smul_dotProduct,smul_eq_mul];ring
/-- In the isometric m=T^-1 tangent frame D^-1, T=D², P=2DSD,
physical scalar velocity covector is 2a Sn before tangent projection. -/
lemma actual_strainCovector(D S:Mat)(hn:D.det≠0)(y n:Vec){a:ℝ}(ap:0<a)(z:D*ᵥy=a•n):
 D*ᵥrrVec (D*D) ((2:ℝ)•(D*S*D)) y=(2*a)•(S*ᵥn):=by
 have E:=Matrix.mul_nonsing_inv D (isUnit_iff_ne_zero.mpr hn)
 have F:D*(D*D)⁻¹*((2:ℝ)•(D*S*D))=(2:ℝ)•(S*D):=by
   rw [Matrix.mul_inv_rev,Matrix.mul_smul]
   calc _=(2:ℝ)•((D*D⁻¹)*(D⁻¹*D)*S*D):=by simp only [Matrix.mul_assoc,Matrix.smul_mul]
        _=_:=by rw [E,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hn),one_mul,one_mul]
 unfold rrVec
 rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,F,Matrix.smul_mulVec,←Matrix.mulVec_mulVec,z,Matrix.mulVec_smul,smul_smul]
/-- *_m u = a *_round(Q u), Δ=a². Thus actual magnetic
DT coordinate coefficient is a^-3*(2a Sn_tan). Original orthonormal
conversion of one external and four internal legs gives a²/√a. -/
lemma actual_DT_weight(a:ℝ)(ap:0<a)(v:ℝ):(sqrt a)^4/sqrt a*(2*a*v/a^3)=2*v/sqrt a:=by
 have E:(sqrt a)^4=a^2:=by rw [show (4:ℕ)=2*2 by decide,pow_mul,sq_sqrt ap.le]
 rw [E];field_simp [ap.ne',(sqrt_pos.2 ap).ne'] <;>ring
/-- Chiral velocity CS=(B∧dC−C∧dB)/2 yields −mixedPair/2
in an oriented tangent m-frame (actual universal mixed Hodge). Both
radial 2forms bring a^-1. Again use actual orthonormal conversion. -/
lemma actual_chiral_weight(a:ℝ)(ap:0<a)(v:ℝ):(sqrt a)^4/sqrt a*(-v/(2*a^2))= -v/(2*sqrt a):=by
 have E:(sqrt a)^4=a^2:=by rw [show (4:ℕ)=2*2 by decide,pow_mul,sq_sqrt ap.le]
 rw [E];field_simp [ap.ne',(sqrt_pos.2 ap).ne'] <;>ring
def rrDiff(f:ℝ)(w:Fin 5→ℝ):ℝ:=scalarRRdiag (scalarFullFive f w) 1-scalarRRdiag (scalarFullFive f w) 2
def rrCross(f:ℝ)(u v:Fin 5→ℝ):ℝ:=rrDiff f (u+v)-rrDiff f u-rrDiff f v
lemma actual_cross_stress(f:ℝ)(u v:Fin 5→ℝ):rrCross f u v=∑j:Fin 5,u j*v j:=by
 unfold rrCross rrDiff
 simp_rw [actual_scalar_RR_difference,Pi.add_apply]
 rw [←mul_sub,←mul_sub,←sum_sub_distrib,←sum_sub_distrib,mul_sum]
 apply sum_congr rfl;intro j _;ring
def mlp(A B:AData)(n:Vec):Vec→ₗ[ℝ]ℝ where
 toFun u:=matrixPair (Jgram A B) n u
 map_add' u v:=by unfold matrixPair;simp_rw [Pi.add_apply,mul_add,add_mul,sum_add_distrib]
 map_smul' c u:=by
   unfold matrixPair;simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
   simp_rw [mul_sum]
   apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _;ring
lemma actual_mixed_sum(A B:AData)(n w:Vec)(U:Fin 5→Vec)(v:Fin 5→ℝ)(frame:w=∑j:Fin 5,v j•U j):
 (∑j:Fin 5,v j*mixedPair A B n (U j))=mixedPair A B n w:=by
 simp_rw [actual_mixed_coeff]
 have H:=congrArg (mlp A B n) frame
 simp only [map_sum,map_smul,smul_eq_mul] at H
 exact H.symm
/-- Original RR normal shear cross after exterior √Δ conversion.
The chiral derivative pair is the literal CS Hodge source from prior
universal chiral mixed module, and U genuine complete tangent frame. -/
theorem actual_RR_strain_cross(a f:ℝ)(ap:0<a)(A B:AData)(n w:Vec)(U:Fin 5→Vec)(v:Fin 5→ℝ)
 (frame:w=∑j:Fin 5,v j•U j)(tan:(∑i:Axis,n i*w i)=0):
 a*rrCross f (fun j=>2*v j/sqrt a) (fun j=> -mixedPair A B n (U j)/(2*sqrt a))= -matrixPair (skewJ A B) n w:=by
 rw [actual_cross_stress,mul_sum]
 have E(j:Fin 5):a*((2*v j/sqrt a)*(-mixedPair A B n (U j)/(2*sqrt a)))= -(v j*mixedPair A B n (U j)):=by
   field_simp [(sqrt_pos.2 ap).ne'];rw [sq_sqrt ap.le] <;>ring
 simp_rw [E]
 rw [sum_neg_distrib]
 rw [actual_mixed_sum A B n w U v frame,actual_tangent_current A B n w tan]
#print axioms actual_BHSmag
#print axioms actual_strainCovector
#print axioms actual_DT_weight
#print axioms actual_chiral_weight
#print axioms actual_cross_stress
#print axioms actual_mixed_sum
#print axioms actual_RR_strain_cross
end AdS5CFT4.Moduli.ChiralNonroundGeneralRR
