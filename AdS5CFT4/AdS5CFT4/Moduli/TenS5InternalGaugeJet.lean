import AdS5CFT4.Moduli.TenS5GaugeKineticEinstein
import AdS5CFT4.Moduli.TenS5ScalarMixedConstraint
noncomputable section
namespace AdS5CFT4.Moduli.InternalGaugeJet
open Matrix Finset Real AdS5CFT4.Gauge.KKNonAbelian
open AdS5CFT4.Moduli.GaugeKineticEinstein
open scoped Matrix BigOperators
variable {ι κ:Type*}[Fintype ι][DecidableEq ι][Fintype κ][DecidableEq κ]
/-- Vertical Ricci from the true selected pure bracket Koszul frame. -/
lemma actual_vertical_curvature(c:ℝ):ric c 2=c^2/2:=by
 norm_num [ric,riem,gam,br,Fin.sum_univ_succ] <;>ring
namespace RRSupports
abbrev Ix:=Fin 10
def idx(i:Fin 5):Ix:=⟨5+i.val,by omega⟩
def slot(k:Fin 4):Finset Ix:=if k=0 then {0,3,4,5,6} else if k=1 then {0,3,4,7,8} else if k=2 then {1,2,7,8,9} else {1,2,5,6,9}
def ins(i:Ix)(S:Finset Ix):ℤ:=(-1:ℤ) ^ (S.filter (fun j => j < i)).card
def weight(i j:Fin 5)(a b:Fin 4):ℤ:=
 if idx i∈slot a ∧ idx j∈slot b ∧ (slot a).erase (idx i)=(slot b).erase (idx j) then
   ins (idx i) ((slot a).erase (idx i))*ins (idx j) ((slot b).erase (idx j))*(if (0:Ix)∈(slot a).erase (idx i) then -1 else 1) else 0
def diagSign(i:Fin 5)(a:Fin 4):ℤ:=if i.val<2 then (if a=0 then -1 else if a=3 then 1 else 0) else if i.val<4 then (if a=1 then -1 else if a=2 then 1 else 0) else if a=2∨a=3 then 1 else 0
/-- Actual erased four-slot supports, time-index raising included. -/
lemma actual_weight(i j:Fin 5)(a b:Fin 4):weight i j a b=if a=b∧i=j then diagSign i a else 0:=by
 exact (show ∀i j:Fin 5,∀a b:Fin 4,weight i j a b=if a=b∧i=j then diagSign i a else 0 by decide) i j a b
def amp(a b:ℝ)(k:Fin 4):ℝ:=if k=0∨k=2 then a else b
/-- 4!/96=1/4 outside, standard skew-block frame and orthogonal
covariance are geometric inputs. Actual support weights show zero
cross terms and |α|²δ−2ι_iα·ι_jα. -/
theorem actual_angular_weight(a b:ℝ)(i j:Fin 5):
 (∑k:Fin 4,∑l:Fin 4,amp a b k*amp a b l*(weight i j k l:ℝ))=
 if i=j then if i.val<2 then b^2-a^2 else if i.val<4 then a^2-b^2 else a^2+b^2 else 0:=by
 simp_rw [actual_weight]
 fin_cases i <;>fin_cases j <;>norm_num [diagSign,amp,Fin.sum_univ_succ] <;>ring
end RRSupports
def zVec(T F:PMat ι)(y:ι→ℝ):ι→ℝ:=T⁻¹*ᵥ(F*ᵥy)
def bil(T:PMat ι)(u w:ι→ℝ):ℝ:=u⬝ᵥ(T⁻¹*ᵥw)
def eMat(T F:PMat ι):PMat ι:=T⁻¹*F*T⁻¹*F*T⁻¹
lemma actual_KTy(T F:PMat ι)(hn:T.det≠0)(y:ι→ℝ):
 gaugeTensor T F*ᵥ(T*ᵥy)=zVec T F y:=by
 unfold gaugeTensor zVec
 rw [Matrix.mulVec_mulVec,Matrix.mul_assoc (T⁻¹*F) T⁻¹ T,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hn),mul_one,←Matrix.mulVec_mulVec]
lemma actual_KTK(T F:PMat ι)(hn:T.det≠0):
 gaugeTensor T F*T*gaugeTensor T F=eMat T F:=by
 unfold gaugeTensor eMat
 rw [Matrix.mul_assoc (T⁻¹*F) T⁻¹ T,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hn),mul_one]
 simp only [Matrix.mul_assoc]
/-- Actual rank correction of RR two-form inner norm on angular pairs. -/
theorem actual_projected_interior(T F:PMat ι)(hs:Tᵀ=T)(hf:Fᵀ= -F)(hn:T.det≠0)(y u w:ι→ℝ):
 (gaugeTensor T F*ᵥu)⬝ᵥ(tangentQ T y*ᵥ(gaugeTensor T F*ᵥw))=
 -(u⬝ᵥ(eMat T F*ᵥw))-(zVec T F y⬝ᵥu)*(zVec T F y⬝ᵥw)/qWarp T y:=by
 let K:=gaugeTensor T F
 have skew:Kᵀ= -K:=gaugeTensor_skew T F hs hf
 have A:(K*ᵥu)⬝ᵥ(T*ᵥ(K*ᵥw))= -(u⬝ᵥ(eMat T F*ᵥw)):=by
   rw [dotProduct_comm (K*ᵥu),←Matrix.dotProduct_transpose_mulVec K u (T*ᵥ(K*ᵥw)),skew,Matrix.neg_mulVec,dotProduct_neg,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec]
   rw [actual_KTK T F hn]
 have B(v:ι→ℝ):(K*ᵥv)⬝ᵥ(T*ᵥy)= -(zVec T F y⬝ᵥv):=by
   rw [dotProduct_comm (K*ᵥv),←Matrix.dotProduct_transpose_mulVec K v (T*ᵥy),skew,Matrix.neg_mulVec,dotProduct_neg,actual_KTy T F hn,dotProduct_comm v]
 change (K*ᵥu)⬝ᵥ(tangentQ T y*ᵥ(K*ᵥw))=_
 unfold tangentQ
 rw [Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.vecMulVec_mulVec,dotProduct_sub,dotProduct_smul,dotProduct_smul,A,B u,dotProduct_comm (T*ᵥy) (K*ᵥw),B w]
 simp only [op_smul_eq_smul,smul_eq_mul]
 ring
/-- Actual pure F² angular curvature at B=0 event, DT=0, one
spacelike horizontal plane F_B12, other jets frozen. True vertical
bracket +c²/2 yields geo, actual original F5 2+3 support norm and
frame covariance yield rr. Not the whole mixed-jet Einstein system. -/
theorem actual_internal_gauge_residual(T F:PMat ι)(hs:Tᵀ=T)(hf:Fᵀ= -F)(hn:T.det≠0)(y u w:ι→ℝ)(D:0<qWarp T y)
 (E:Matrix ι κ ℝ)(frame:E*Eᵀ=tangentQ T y)
 {a L:ℝ}(ap:0<a)(lp:0<L)(ha:a^2=qWarp T y)(R10 S10:ℝ)
 (geo:R10=1/(2*a^2)*(L^2/a*(zVec T F y⬝ᵥu))*(L^2/a*(zVec T F y⬝ᵥw)))
 (rr:S10=(L/sqrt a)^2*normTwo (projected T F E)/4*(L^2/a*bil T u w)-
 ((L^3/(a*sqrt a))^2/2)*(a/L^2)*((gaugeTensor T F*ᵥu)⬝ᵥ(tangentQ T y*ᵥ(gaugeTensor T F*ᵥw)))):
 qWarp T y/L^4*(R10-S10)= -(u⬝ᵥ(eMat T F*ᵥw))/2+(gaugeSq T F/8+normalGauge T F y/4)*bil T u w:=by
 have sA:(L/sqrt a)^2=L^2/a:=by rw [div_pow,sq_sqrt ap.le]
 have sB:(L^3/(a*sqrt a))^2=L^6/a^3:=by rw [div_pow,mul_pow,sq_sqrt ap.le];ring
 rw [geo,rr,actual_tangent_two_norm T F hs hf hn y D.ne' E frame,actual_projected_interior T F hs hf hn y u w,sA,sB,←ha]
 field_simp [ap.ne',lp.ne'] <;>ring
#print axioms actual_vertical_curvature
#print axioms RRSupports.actual_weight
#print axioms RRSupports.actual_angular_weight
#print axioms actual_KTK
#print axioms actual_projected_interior
#print axioms actual_internal_gauge_residual
end AdS5CFT4.Moduli.InternalGaugeJet
