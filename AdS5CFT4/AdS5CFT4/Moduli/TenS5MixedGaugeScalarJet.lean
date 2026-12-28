import AdS5CFT4.Moduli.TenS5ScalarBianchiEuler
import AdS5CFT4.Moduli.TenS5GaugeKineticEinstein
import AdS5CFT4.Moduli.TenS5InternalScalarJet
noncomputable section
namespace AdS5CFT4.Moduli.MixedGaugeScalarJet
open Matrix Finset Real AdS5CFT4.Gauge.KKNonAbelian
open AdS5CFT4.Moduli.ScalarMixedConstraint AdS5CFT4.Moduli.ScalarKineticEinstein
open AdS5CFT4.Moduli.GaugeKineticEinstein
open scoped Matrix BigOperators
variable {ι:Type*}[Fintype ι][DecidableEq ι]
/-- True mixed metric slice component of G′G⁻¹G′, at B2=0. -/
lemma actual_cross_square(H Hp:PMat ι)(hs:Hᵀ=H)(ps:Hpᵀ=Hp)(hn:H.det≠0)(a da:ℝ)(v w:ι→ℝ):
 da/a*((H*ᵥv)⬝ᵥw)+(H*ᵥv)⬝ᵥ(H⁻¹*ᵥ(Hp*ᵥw))=da/a*((H*ᵥv)⬝ᵥw)+(Hp*ᵥv)⬝ᵥw:=by
 rw [sym_pair H hs v (H⁻¹*ᵥ(Hp*ᵥw)),Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hn),Matrix.one_mulVec,←sym_pair Hp ps v w]
namespace RRPair
abbrev Ix:=Fin 10
def idx(i:Fin 5):Ix:=⟨5+i.val,by omega⟩
def se(v:Fin 5):Finset Ix:=insert (idx v) {0,2,3,4}
def ge(i j:Fin 5):Finset Ix:=insert (idx i) (insert (idx j) {0,3,4})
def ss(v:Fin 5)(b:Bool):Finset Ix:=if b then se v else univ\se v
def gs(i j:Fin 5)(b:Bool):Finset Ix:=if b then ge i j else univ\ge i j
def sc(v:Fin 5)(b:Bool):ℤ:=if b then -1 else (-1:ℤ)^v.val
def gc(i j:Fin 5)(b:Bool):ℤ:=if b then -1 else (-1:ℤ)^(i.val+j.val+1)
def ins(k:Ix)(S:Finset Ix):ℤ:=(-1:ℤ) ^ (S.filter (fun x => x < k)).card
def weight(k:Fin 5)(A B:Finset Ix):ℤ:=if (2:Ix)∈A∧idx k∈B∧A.erase 2=B.erase (idx k) then
 ins 2 (A.erase 2)*ins (idx k) (B.erase (idx k))*(if (0:Ix)∈A.erase 2 then -1 else 1) else 0
def cross(v i j k:Fin 5):ℤ:=∑a:Bool,∑b:Bool,sc v a*gc i j b*(weight k (ss v a) (gs i j b)+weight k (gs i j b) (ss v a))
/-- Actual signed support overlap of scalar and gauge Q-form.
Factor 4!/96 outside yields 1/2∑ᵥ αᵥ βᵥₖ. -/
lemma actual_cross_weight(v i j k:Fin 5)(ij:i<j):cross v i j k=2*(if v=i∧k=j then 1 else if v=j∧k=i then -1 else 0):=by
 exact (show ∀v i j k:Fin 5,i<j→cross v i j k=2*(if v=i∧k=j then 1 else if v=j∧k=i then -1 else 0) by decide) v i j k ij
end RRPair
def z(T F:PMat ι)(y:ι→ℝ):ι→ℝ:=T⁻¹*ᵥ(F*ᵥy)
def skewJet(T P F G:PMat ι):PMat ι:=T⁻¹*G*T⁻¹-T⁻¹*P*T⁻¹*F*T⁻¹-T⁻¹*F*T⁻¹*P*T⁻¹
lemma actual_right_jet(T P F G:PMat ι)(hn:T.det≠0):
 skewJet T P F G*T=T⁻¹*G-T⁻¹*P*T⁻¹*F-T⁻¹*F*T⁻¹*P:=by
 unfold skewJet
 simp only [Matrix.sub_mul,Matrix.mul_assoc,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hn),mul_one]
lemma actual_KTy(T F:PMat ι)(hn:T.det≠0)(y:ι→ℝ):gaugeTensor T F*ᵥ(T*ᵥy)=z T F y:=by
 unfold gaugeTensor z
 rw [Matrix.mulVec_mulVec,Matrix.mul_assoc (T⁻¹*F) T⁻¹ T,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hn),mul_one,←Matrix.mulVec_mulVec]
/-- Actual scalar/gauge cross stress evaluated in angular inverse Q. -/
lemma actual_RR_cross(T P F:PMat ι)(hs:Tᵀ=T)(hf:Fᵀ= -F)(hn:T.det≠0)(y w:ι→ℝ)(D:qWarp T y≠0):
 rrVec T P y⬝ᵥ(tangentQ T y*ᵥ(gaugeTensor T F*ᵥw))=
 -((gaugeTensor T F*ᵥ(P*ᵥy))⬝ᵥw)+relativeWarp T P y*(z T F y⬝ᵥw):=by
 let K:=gaugeTensor T F
 have ks:Kᵀ= -K:=gaugeTensor_skew T F hs hf
 have E(v:ι→ℝ):(K*ᵥw)⬝ᵥv= -((K*ᵥv)⬝ᵥw):=by
   have H:=Matrix.dotProduct_transpose_mulVec K w v
   rw [ks,Matrix.neg_mulVec,dotProduct_neg] at H
   rw [dotProduct_comm (K*ᵥw) v,←H,dotProduct_comm w (K*ᵥv)]
 change rrVec T P y⬝ᵥ(tangentQ T y*ᵥ(K*ᵥw))=_
 rw [←actual_Q_symmetric T hs y,Matrix.dotProduct_transpose_mulVec,actual_Q_scalar T P hs hn y D]
 rw [dotProduct_sub,dotProduct_smul,smul_eq_mul,E (P*ᵥy),E (T*ᵥy),actual_KTy T F hn]
 ring
/-- Original selected normal-coordinate mixed covariant Ricci,
from metric jet G″₂W−(G′G⁻¹G′)₂W and h=L²/a m.
At connection zero ∂1 B2=F, ∂1²B2=G; other intrinsic mixed terms
zero in selected geometry. -/
def rawGeom(L a:ℝ)(T P F G:PMat ι)(y w:ι→ℝ):ℝ:=
 -1/(2*a)*(L^2/a*(z T G y⬝ᵥw)+L^2/a*(-(((T⁻¹*P*T⁻¹)*ᵥ(F*ᵥy))⬝ᵥw)-relativeWarp T P y/2*(z T F y⬝ᵥw))-relativeWarp T P y/2*(L^2/a*(z T F y⬝ᵥw)))
/-- Original signed physical cross source with scalar L/a² covector,
gauge L³/(a√a) two-form, true angular inverse and external conversion. -/
def rawRR(L a:ℝ)(T P F:PMat ι)(y w:ι→ℝ):ℝ:=
 sqrt a/2*(L/a^2)*(L^3/(a*sqrt a))*(a/L^2)*(rrVec T P y⬝ᵥ(tangentQ T y*ᵥ(gaugeTensor T F*ᵥw)))
/-- Selected mixed PF+F′ residual is exactly ∂(S F S).
Single spacelike plane, scalar normal derivative only, D₂T=0
and F∧F=0, so current and CS absent for this event. -/
theorem actual_mixed_gauge_scalar(T P F G:PMat ι)(hs:Tᵀ=T)(hf:Fᵀ= -F)(hn:T.det≠0)(y w:ι→ℝ)(D:0<qWarp T y)
 {a L:ℝ}(ap:0<a)(lp:0<L)(ha:a^2=qWarp T y):
 rawGeom L a T P F G y w-rawRR L a T P F y w= -L^2/(2*qWarp T y)*(((skewJet T P F G*T)*ᵥy)⬝ᵥw):=by
 unfold rawGeom rawRR
 rw [actual_RR_cross T P F hs hf hn y w D.ne',actual_right_jet T P F G hn]
 unfold z gaugeTensor
 simp only [Matrix.sub_mulVec,sub_dotProduct,Matrix.mulVec_mulVec,Matrix.mul_assoc]
 rw [←ha]
 field_simp [ap.ne',lp.ne',(sqrt_pos.mpr ap).ne'] <;>ring
#print axioms actual_cross_square
#print axioms RRPair.actual_cross_weight
#print axioms actual_right_jet
#print axioms actual_RR_cross
#print axioms actual_mixed_gauge_scalar
end AdS5CFT4.Moduli.MixedGaugeScalarJet
