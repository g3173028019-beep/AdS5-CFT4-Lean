import AdS5CFT4.Moduli.TenS5ChiralNonroundGeneralMetricRead
import AdS5CFT4.Moduli.TenS5ChiralNonroundGeneralJet
noncomputable section
namespace AdS5CFT4.Moduli.ChiralNonroundGeneralMetric
open Matrix Finset AdS5CFT4.Moduli.ChiralTTGeometry
open AdS5CFT4.Moduli.ChiralHermitianGram (AData mag2)
open AdS5CFT4.Moduli.ChiralHermitianScalarSource (magCross)
open AdS5CFT4.Moduli.ChiralHermitianHessian (rawS)
open AdS5CFT4.Moduli.ChiralGeneralTT (dataPolar magPair actual_mag_path actual_data_Spath)
open scoped BigOperators Matrix
def pol(A B:AData)(n:Vec)(U:Frame):M5:=Uᵀ*(Matrix.of (dataPolar A B n):M6)*U
lemma actual_shape_path(A B:AData)(n:Vec)(U:Frame)(t:ℝ):shape (A+t•B) n U=shape A n U+t•pol A B n U+t^2•shape B n U:=by
 have E:amb (A+t•B) n=amb A n+t•(Matrix.of (dataPolar A B n):M6)+t^2•amb B n:=by
   ext i j;change rawS (A+t•B) n i j=rawS A n i j+t*dataPolar A B n i j+t^2*rawS B n i j;exact actual_data_Spath A B n i j t
 unfold shape pol;rw [E];simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul]
lemma actual_mag_pair(A B:AData):magPair A B=magCross A B:=by
 have H:=actual_mag_path A B 1
 simp at H;unfold magCross;linarith
lemma actual_pol_trace(A B:AData)(n:Vec)(nu:(∑i:Axis,n i^2)=1)(U:Frame)(frame:U*Uᵀ=1-vecMulVec n n):
 (pol A B n U).trace=4*magCross A B:=by
 have E:=congrArg Matrix.trace (actual_shape_path A B n U 1)
 simp only [one_smul,one_pow,Matrix.trace_add] at E
 rw [actual_trace _ n nu U frame,actual_trace _ n nu U frame,actual_trace _ n nu U frame] at E
 unfold magCross;linarith
def χvel(A B:AData)(n:Vec)(U:Frame):M5:=(magCross A B/4)•(1:M5)-(1/2:ℝ)•pol A B n U
lemma actual_chiral_path(A B:AData)(n:Vec)(U:Frame)(t:ℝ):shift (A+t•B) n U=shift A n U+t•χvel A B n U+t^2•shift B n U:=by
 unfold shift χvel;rw [actual_mag_path,actual_mag_pair,actual_shape_path]
 ext i j;simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul];ring
lemma scalar_poly_jet(a b c:ℝ):HasDerivAt (fun t:ℝ=>a+t*b+t^2*c) b 0:=by
 have I:HasDerivAt (fun t:ℝ=>t) 1 0:=hasDerivAt_id' 0
 have L:HasDerivAt (fun t:ℝ=>a+t*b) b 0:=by
   exact ((I.mul_const b).const_add a).congr_deriv (by ring)
 have R:HasDerivAt (fun t:ℝ=>t^2*c) 0 0:=by
   apply ((I.fun_pow 2).mul_const c).congr_deriv
   norm_num
 exact (L.fun_add R).congr_deriv (by ring)
lemma actual_chiral_jet(A B:AData)(n:Vec)(U:Frame)(i j:Fin 5):HasDerivAt (fun t:ℝ=>shift (A+t•B) n U i j) (χvel A B n U i j) 0:=by
 let a:ℝ:=shift A n U i j
 let b:ℝ:=χvel A B n U i j
 let c:ℝ:=shift B n U i j
 have E:(fun t:ℝ=>shift (A+t•B) n U i j)=(fun t:ℝ=>a+t*b+t^2*c):=by
   funext t;rw [actual_chiral_path];simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,a,b,c]
 exact (congrArg (fun f:ℝ→ℝ=>HasDerivAt f b 0) E.symm).mp (scalar_poly_jet a b c)
lemma actual_χtrace(A B:AData)(n:Vec)(nu:(∑i:Axis,n i^2)=1)(U:Frame)(frame:U*Uᵀ=1-vecMulVec n n):
 (χvel A B n U).trace= -3*magCross A B/4:=by
 unfold χvel;rw [Matrix.trace_sub,Matrix.trace_smul,Matrix.trace_smul,Matrix.trace_one,actual_pol_trace A B n nu U frame];norm_num [smul_eq_mul] <;>ring
def tshape(S:M6)(U:Frame):M5:=Uᵀ*S*U
def Tvel(S:M6)(q:ℝ)(U:Frame):M5:=(-q)•(1:M5)-(2:ℝ)•tshape S U
/-- Genuine relative internal metric derivative in fixed coordinate
frame E=D U, with T=D², P=2DSD and a'/a=q. Derivative of
h=a^-1 T^-1 on the tangent; symmetric D and commuting selected
strain are physical inputs (actual D path independently verified). -/
def pureRead(D S:M6)(q:ℝ)(U:Frame):M5:=Uᵀ*D*((-q)•(D*D)⁻¹-(D*D)⁻¹*((2:ℝ)•(D*S*D))*(D*D)⁻¹)*D*U
lemma actual_pureRead(D S:M6)(hn:D.det≠0)(q:ℝ)(U:Frame)(ortho:Uᵀ*U=1):pureRead D S q U=Tvel S q U:=by
 have C:D*(D*D)⁻¹*D=1:=by
   rw [Matrix.mul_inv_rev]
   calc _=(D*D⁻¹)*(D⁻¹*D):=by simp only [Matrix.mul_assoc]
        _=_:=by rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hn),Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hn),mul_one]
 have E:D*((-q)•(D*D)⁻¹-(D*D)⁻¹*((2:ℝ)•(D*S*D))*(D*D)⁻¹)*D=(-q)•(1:M6)-(2:ℝ)•S:=by
   calc _=(-q)•(D*(D*D)⁻¹*D)-(2:ℝ)•((D*(D*D)⁻¹*D)*S*(D*(D*D)⁻¹*D)):=by simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc]
        _=_:=by rw [C,one_mul,mul_one]
 unfold pureRead Tvel tshape
 calc _=Uᵀ*(D*((-q)•(D*D)⁻¹-(D*D)⁻¹*((2:ℝ)•(D*S*D))*(D*D)⁻¹)*D)*U:=by simp only [Matrix.mul_assoc]
      _=_:=by rw [E];simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,ortho]
lemma actual_tshape_trace(S:M6)(n:Vec)(tr:S.trace=0)(U:Frame)(frame:U*Uᵀ=1-vecMulVec n n):
 (tshape S U).trace= -(n⬝ᵥ(S*ᵥn)):=by
 unfold tshape
 calc (Uᵀ*S*U).trace=(S*(U*Uᵀ)).trace:=by rw [Matrix.mul_assoc Uᵀ S U,Matrix.trace_mul_comm,Matrix.mul_assoc]
      _=_:=by rw [frame,Matrix.mul_sub,Matrix.mul_one,Matrix.mul_vecMulVec,Matrix.trace_sub,Matrix.trace_vecMulVec,tr,zero_sub,dotProduct_comm]
#print axioms actual_shape_path
#print axioms actual_pol_trace
#print axioms actual_chiral_jet
#print axioms actual_χtrace
#print axioms actual_pureRead
#print axioms actual_tshape_trace
end AdS5CFT4.Moduli.ChiralNonroundGeneralMetric
