import AdS5CFT4.Moduli.TenS5ScalarMixedConstraint
noncomputable section
namespace AdS5CFT4.Moduli.InternalScalarJet
open Matrix Finset Real AdS5CFT4.Gauge.KKNonAbelian
open AdS5CFT4.Moduli.ScalarKineticEinstein AdS5CFT4.Moduli.ScalarMixedConstraint
open scoped Matrix BigOperators
variable {ι κ:Type*}[Fintype ι][DecidableEq ι][Fintype κ][DecidableEq κ]
/-- True slice rows of original sparse Christoffel curvature. -/
lemma actual_slice_ricci(c cd:ℝ)(A B Ad Bd:PMat κ)(i j:κ):
 ric c cd A B Ad Bd (some i) (some j)=Ad i j+(c+B.trace)*A i j-(A*B) i j-(A*B) j i:=by
 simp [ric,dΓ,Γ,Fintype.sum_option,Matrix.trace,Matrix.diag,Matrix.mul_apply,sum_add_distrib,sum_sub_distrib,sum_neg_distrib,mul_sum,sum_mul] <;>ring_nf
 all_goals
   simp_rw [show ∀ k:κ,B k j*A i k=A i k*B k j from fun k=>mul_comm _ _]
   rw [Finset.mul_sum];ring
/-- Original normal slices G(u), B=G⁻¹G′/2, C=B′.
Metric jet relations A=−GB/a, A′=−GC/a−2GB²/a+2cGB/a. -/
theorem actual_normal_slice(c cd a:ℝ)(G B C Bd:PMat κ)(i j:κ)
 (tr:B.trace=c)(comm:(G*(B*B)) j i=(G*(B*B)) i j):
 ric c cd ((-1/a)•(G*B)) B ((-1/a)•(G*C)-(2/a)•(G*(B*B))+(2*c/a)•(G*B)) Bd (some i) (some j)=(-1/a)*(G*C) i j:=by
 rw [actual_slice_ricci,tr,Matrix.smul_mul,Matrix.mul_assoc G B B]
 simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,comm]
 ring
lemma actual_SQS(T:PMat ι)(hs:Tᵀ=T)(hn:T.det≠0)(y:ι→ℝ):
 T⁻¹*tangentQ T y*T⁻¹=T⁻¹-(qWarp T y)⁻¹•vecMulVec y y:=by
 rw [Matrix.mul_assoc,actual_tangentQ_times_inverse T hs hn y]
 unfold tiltP
 rw [Matrix.mul_sub,mul_one,Matrix.mul_smul,Matrix.mul_vecMulVec,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hn),Matrix.one_mulVec]
/-- Ambient inverse first/second jets for actual P=T′, R=T″. -/
def mOne(T P:PMat ι):PMat ι:= -(T⁻¹*P*T⁻¹)
def mTwo(T P R:PMat ι):PMat ι:=(2:ℝ)•(T⁻¹*P*T⁻¹*P*T⁻¹)-T⁻¹*R*T⁻¹
def shapeJet(T P R:PMat ι)(y:ι→ℝ):PMat ι:=mTwo T P R-mOne T P*tangentQ T y*mOne T P
def kinMat(T P R:PMat ι):PMat ι:=T⁻¹*(R-P*T⁻¹*P)*T⁻¹
lemma actual_rank_pull(T P:PMat ι)(hs:Tᵀ=T)(ps:Pᵀ=P)(y:ι→ℝ):
 (T⁻¹*P)*vecMulVec y y*(P*T⁻¹)=vecMulVec (rrVec T P y) (rrVec T P y):=by
 rw [Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,←Matrix.mulVec_mulVec,←Matrix.mulVec_transpose,Matrix.transpose_mul,Matrix.transpose_nonsing_inv,hs,ps,←Matrix.mulVec_mulVec]
 rfl
theorem actual_shape_jet(T P R:PMat ι)(hs:Tᵀ=T)(ps:Pᵀ=P)(hn:T.det≠0)(y:ι→ℝ):
 shapeJet T P R y= -kinMat T P R+(qWarp T y)⁻¹•vecMulVec (rrVec T P y) (rrVec T P y):=by
 have J:mOne T P*tangentQ T y*mOne T P=(T⁻¹*P)*(T⁻¹*tangentQ T y*T⁻¹)*(P*T⁻¹):=by
   unfold mOne
   simp only [Matrix.neg_mul,Matrix.mul_neg,neg_neg,Matrix.mul_assoc]
 unfold shapeJet
 rw [J,actual_SQS T hs hn y,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,actual_rank_pull T P hs ps y]
 unfold mTwo kinMat
 rw [Matrix.mul_sub,Matrix.sub_mul,two_smul]
 simp only [Matrix.mul_assoc]
 abel
lemma actual_ell_jet(d p r:ℝ)(hd:d≠0):
 HasDerivAt (fun s:ℝ=>(p+r*s)/(d+p*s+r*s^2/2)) (r/d-(p/d)^2) 0:=by
 have N:HasDerivAt (fun s:ℝ=>p+r*s) r 0:=by
   convert (hasDerivAt_const (0:ℝ) p).add ((hasDerivAt_id' (0:ℝ)).const_mul r) using 1 <;>simp [Pi.add_apply]
 have D:HasDerivAt (fun s:ℝ=>d+p*s+r*s^2/2) p 0:=by
   apply (((hasDerivAt_const (0:ℝ) d).add ((hasDerivAt_id' (0:ℝ)).const_mul p)).add ((((hasDerivAt_id' (0:ℝ)).pow 2).const_mul r).div_const 2)).congr_deriv
   norm_num
 apply (N.div D (by simpa using hd)).congr_deriv
 norm_num
 field_simp [hd] <;>ring
namespace AlignedRR
abbrev Ix:=Fin 10
def idx(i:Fin 5):Ix:=⟨5+i.val,by omega⟩
def slot(b:Bool):Finset Ix:=if b then {0,2,3,4,5} else {1,6,7,8,9}
def coeff(b:Bool):ℤ:=if b then -1 else 1
def sgn(i:Ix)(S:Finset Ix):ℤ:=(-1:ℤ) ^ (S.filter (fun j => j < i)).card
def weight(i j:Fin 5)(a b:Bool):ℤ:=
 if idx i∈slot a ∧ idx j∈slot b ∧ (slot a).erase (idx i)=(slot b).erase (idx j) then
   sgn (idx i) ((slot a).erase (idx i))*sgn (idx j) ((slot b).erase (idx j))*(if (0:Ix)∈(slot a).erase (idx i) then -1 else 1) else 0
/-- Actual signed ordered interior contraction, 4!/96 factor outside.
Frame covariance of aligned α is physical input. -/
lemma actual_aligned_weight(i j:Fin 5):
 (∑a:Bool,∑b:Bool,coeff a*coeff b*weight i j a b)=if i=j then if i=0 then -1 else 1 else 0:=by
 exact (show ∀i j:Fin 5,(∑a:Bool,∑b:Bool,coeff a*coeff b*weight i j a b)=if i=j then if i=0 then -1 else 1 else 0 by decide) i j
end AlignedRR
def form(M:PMat ι)(u w:ι→ℝ):ℝ:=(M*ᵥu)⬝ᵥw
lemma form_sub(A B:PMat ι)(u w:ι→ℝ):form (A-B) u w=form A u w-form B u w:=by simp [form,Matrix.sub_mulVec,sub_dotProduct]
lemma form_add(A B:PMat ι)(u w:ι→ℝ):form (A+B) u w=form A u w+form B u w:=by simp [form,Matrix.add_mulVec,add_dotProduct]
lemma form_neg(A:PMat ι)(u w:ι→ℝ):form (-A) u w= -form A u w:=by simp [form,Matrix.neg_mulVec,neg_dotProduct]
lemma form_scale(c:ℝ)(A:PMat ι)(u w:ι→ℝ):form (c•A) u w=c*form A u w:=by rw [form,Matrix.smul_mulVec,smul_dotProduct,smul_eq_mul];rfl
lemma form_rank(v u w:ι→ℝ):form (vecMulVec v v) u w=(v⬝ᵥu)*(v⬝ᵥw):=by
 unfold form;rw [Matrix.vecMulVec_mulVec,smul_dotProduct,op_smul_eq_smul,smul_eq_mul]
def mMet(T:PMat ι)(u w:ι→ℝ):ℝ:=form T⁻¹ u w
def ellDot(T P R:PMat ι)(y:ι→ℝ):ℝ:=qWarp R y/qWarp T y-(relativeWarp T P y)^2
def geomRead(T P R:PMat ι)(y u w:ι→ℝ):ℝ:=ellDot T P R y*mMet T u w/4-form (shapeJet T P R y) u w/2
def rrRead(T P:PMat ι)(y u w:ι→ℝ):ℝ:=
 (q2 T P y-(relativeWarp T P y)^2)*mMet T u w/4-(rrVec T P y⬝ᵥu)*(rrVec T P y⬝ᵥw)/(2*qWarp T y)
/-- Original mixed scalar F5 coefficient L/a² rrVec, actual angular norm
h⁻¹=(a/L²)Q and h=(L²/a)m. Original physical source scaled Δ/L². -/
lemma physical_RR_internal(T P:PMat ι)(hs:Tᵀ=T)(ps:Pᵀ=P)(hn:T.det≠0)(y u w:ι→ℝ)(D:0<qWarp T y)
 {a L:ℝ}(ap:0<a)(lp:0<L)(ha:a^2=qWarp T y):
 qWarp T y/L^2*((L^2/a^4)/4*((a/L^2)*((rrVec T P y)⬝ᵥ(tangentQ T y*ᵥrrVec T P y))*(L^2/a*mMet T u w)-2*(rrVec T P y⬝ᵥu)*(rrVec T P y⬝ᵥw)))=rrRead T P y u w:=by
 rw [actual_RR_ambient_norm T P hs ps hn y D.ne']
 unfold rrRead
 rw [←ha]
 field_simp [ap.ne',lp.ne'] <;>ring
/-- True Ric10−RR selected spacelike normal derivative sector scaled
Δ/L², zero connection; physical slice jets and frame covariance inputs,
not full dynamical angular equations with gauge sources. -/
theorem actual_internal_scalar_residual(T P R:PMat ι)(hs:Tᵀ=T)(ps:Pᵀ=P)(hn:T.det≠0)(y u w:ι→ℝ)(D:0<qWarp T y):
 geomRead T P R y u w-rrRead T P y u w=form (kinMat T P R) u w/2+(qWarp (R-P*T⁻¹*P) y/qWarp T y)*mMet T u w/4:=by
 unfold geomRead rrRead ellDot q2
 rw [actual_shape_jet T P R hs ps hn y,form_add,form_neg,form_scale,form_rank]
 have H:qWarp (R-P*T⁻¹*P) y=qWarp R y-qWarp (P*T⁻¹*P) y:=by
   unfold qWarp;rw [Matrix.sub_mulVec,dotProduct_sub]
 rw [H]
 field_simp [D.ne'] <;>ring
#print axioms actual_slice_ricci
#print axioms actual_normal_slice
#print axioms actual_shape_jet
#print axioms actual_ell_jet
#print axioms AlignedRR.actual_aligned_weight
#print axioms physical_RR_internal
#print axioms actual_internal_scalar_residual
end AdS5CFT4.Moduli.InternalScalarJet
