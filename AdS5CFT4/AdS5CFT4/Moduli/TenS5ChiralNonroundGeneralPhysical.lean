import AdS5CFT4.Moduli.TenS5ChiralNonroundGeneralPhysicalRead
import AdS5CFT4.Moduli.TenS5ChiralNonroundGeneralEH
noncomputable section
namespace AdS5CFT4.Moduli.ChiralNonroundGeneralPhysical
open Matrix Finset Real AdS5CFT4.Moduli.ChiralTTGeometry
open AdS5CFT4.Moduli.ChiralHermitianGram (AData)
open AdS5CFT4.Moduli.ChiralHermitianScalarSource (magCross)
open AdS5CFT4.Moduli.ChiralUniversalMixed (mixedPair matrixPair skewJ)
open ChiralNonroundGeneralMetric ChiralNonroundGeneralProjection ChiralNonroundGeneralJet ChiralNonroundGeneralEH
open scoped BigOperators Matrix
def physEH(A B:AData)(d s y n:Vec)(U:Frame):ℝ:=
 ehMix (pureRead (diagonal d) (diagonal s) (q d s y) U) (χvel A B n U)
def physRR(A B:AData)(s n:Vec)(U:Frame)(a f:ℝ):ℝ:=
 a*ChiralNonroundGeneralRR.rrCross f (fun j=>2*coeff U (w s n) j/sqrt a) (fun j=> -mixedPair A B n (U.col j)/(2*sqrt a))
lemma actual_strain_trace(s n:Vec)(tr:∑i:Axis,s i=0)(U:Frame)(frame:U*Uᵀ=1-vecMulVec n n):
 (tshape (diagonal s) U).trace= -realQ s n:=by
 have H:(diagonal s:M6).trace=0:=by rw [Matrix.trace_diagonal];exact tr
 rw [actual_tshape_trace _ n H U frame,actual_qDot]
/-- Exact measure trace conditions for genuine normal geometry: each
part has 6c+Tr l=0. Thus actual_normal_EH applies to their sum. -/
lemma actual_measure_pair(A B:AData)(d s y n:Vec)(hd:∀i,0<d i)(tr:∑i:Axis,s i=0)
 (nu:∑i:Axis,n i^2=1){a:ℝ}(ap:0<a)(ha:a^2=Δ0 d y)(z:∀i,z0 d y i=a*n i)
 (U:Frame)(ortho:Uᵀ*U=1)(frame:U*Uᵀ=1-vecMulVec n n):
 6*(q d s y/2)+(pureRead (diagonal d) (diagonal s) (q d s y) U).trace=0∧
 6*(magCross A B/8)+(χvel A B n U).trace=0:=by
 have hn:(diagonal d:M6).det≠0:=by rw [Matrix.det_diagonal];exact prod_ne_zero_iff.mpr (fun i _=>(hd i).ne')
 constructor
 · rw [actual_pureRead _ _ hn _ U ortho,actual_qRead d s y n ap.ne' ha z]
   unfold Tvel;rw [Matrix.trace_sub,Matrix.trace_smul,Matrix.trace_smul,Matrix.trace_one,actual_strain_trace s n tr U frame]
   norm_num [smul_eq_mul] <;>ring
 · rw [actual_χtrace A B n nu U frame];ring
/-- Actual cancellation of normal-minus-transverse kinetic mixed
coefficient in original 10D Einstein equation. Standard geometric
inputs: regular local commuting diagonal strain, true normalized
sphere frame, smooth BHS C4 angular/mixed derivative and Hodge
isometry as prior physical lemmas. At quadratic chiral order,
BHS angular C4 shift contributes zero by actual_covShift angle-constant
trace; its velocity CS is genuine F5 source (actual_RR_strain_cross).
Positive det-one path from actual_det_path. -/
theorem actual_all_strain_cross(A B:AData)(d s y n:Vec)(hd:∀i,0<d i)(detOne:∏i:Axis,d i=1)(tr:∑i:Axis,s i=0)
 (nu:∑i:Axis,n i^2=1){a:ℝ}(ap:0<a)(ha:a^2=Δ0 d y)(z:∀i,z0 d y i=a*n i)
 (U:Frame)(ortho:Uᵀ*U=1)(frame:U*Uᵀ=1-vecMulVec n n)(f:ℝ):
 physEH A B d s y n U+physicalG3 A B d s y n a U=physRR A B s n U a f:=by
 have hn:(diagonal d:M6).det≠0:=by rw [Matrix.det_diagonal,detOne];norm_num
 unfold physEH
 rw [actual_physicalG3 A B d s y n (fun i=>(hd i).ne') ap.ne' ha z U frame,
     actual_pureRead _ _ hn _ U ortho,actual_qRead d s y n ap.ne' ha z]
 change ehMix (lT (realQ s n) (tshape (diagonal s) U)) (lX (magCross A B) ((1/2:ℝ)•pol A B n U))+
   gCross (prR B n U) (prB B n U) (strainR A s n (realQ s n) U) (strainB A s n (realQ s n) U)=_
 have ht:=actual_strain_trace s n tr U frame
 have hp:(((1/2:ℝ)•pol A B n U):M5).trace=2*magCross A B:=by rw [Matrix.trace_smul,actual_pol_trace A B n nu U frame,smul_eq_mul];ring
 rw [actual_EH_mix _ _ _ _ ht hp,actual_G3_mix A B s n _ U frame,actual_unit_pair A B n nu,actual_mixed_u A B s n nu]
 unfold physRR
 rw [ChiralNonroundGeneralRR.actual_RR_strain_cross a f ap A B n (w s n) (fun j=>U.col j) (coeff U (w s n)) (actual_complete U n _ frame (actual_w_tan s n nu)) (actual_w_tan s n nu)]
 simp only [Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul];ring
/-- Actual remaining selected five-dimensional mixed kinetic Einstein
coefficient b vanishes. Original normal geometry b+EHkin equals
positive G3 source −G3kin and positive F5 source, here polar cross.
No full nonlinear all-mode EOM extrapolation. -/
theorem actual_cross_Einstein_zero(A B:AData)(d s y n:Vec)(hd:∀i,0<d i)(detOne:∏i:Axis,d i=1)(tr:∑i:Axis,s i=0)
 (nu:∑i:Axis,n i^2=1){a:ℝ}(ap:0<a)(ha:a^2=Δ0 d y)(z:∀i,z0 d y i=a*n i)
 (U:Frame)(ortho:Uᵀ*U=1)(frame:U*Uᵀ=1-vecMulVec n n)(f b:ℝ)
 (ein:b+physEH A B d s y n U= -physicalG3 A B d s y n a U+physRR A B s n U a f):b=0:=by
 have H:=actual_all_strain_cross A B d s y n hd detOne tr nu ap ha z U ortho frame f
 linarith
#print axioms actual_strain_trace
#print axioms actual_measure_pair
#print axioms actual_all_strain_cross
#print axioms actual_cross_Einstein_zero
end AdS5CFT4.Moduli.ChiralNonroundGeneralPhysical
