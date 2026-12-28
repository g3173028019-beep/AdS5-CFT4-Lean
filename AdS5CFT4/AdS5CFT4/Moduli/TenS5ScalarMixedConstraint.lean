import AdS5CFT4.Moduli.TenS5ScalarKineticEinstein
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
noncomputable section
namespace AdS5CFT4.Moduli.ScalarMixedConstraint
open AdS5CFT4.Moduli.ScalarKineticEinstein AdS5CFT4.Gauge.KKNonAbelian
open Matrix Finset Real
open scoped Matrix BigOperators
variable {ι κ:Type*}[Fintype ι][DecidableEq ι][Fintype κ][DecidableEq κ]
def rrV (T P:PMat ι)(y:ι→ℝ):ι→ℝ:=rrVec T P (T*ᵥy)
def rWarp (T:PMat ι)(y:ι→ℝ):ℝ:=(T*ᵥy)⬝ᵥ(T*ᵥy)/qWarp T y
lemma sym_pair (A:PMat ι)(h:Aᵀ=A)(x y:ι→ℝ): (A*ᵥx)⬝ᵥy=x⬝ᵥ(A*ᵥy):=by
  calc _=y⬝ᵥ(A*ᵥx):=dotProduct_comm _ _
       _=x⬝ᵥ(A*ᵥy):=by rw [←h,Matrix.dotProduct_transpose_mulVec,h]
lemma qRay (A:PMat ι)(h:Aᵀ=A)(y w:ι→ℝ):
    HasDerivAt (fun s:ℝ=>qWarp A (y+s•w)) (2*((A*ᵥy)⬝ᵥw)) 0:=by
  have E : (fun s:ℝ=>qWarp A (y+s•w))=fun s=>qWarp A y+2*((A*ᵥy)⬝ᵥw)*s+qWarp A w*s^2:=by
    funext s;unfold qWarp
    rw [Matrix.mulVec_add,Matrix.mulVec_smul,add_dotProduct,dotProduct_add,dotProduct_add,
      dotProduct_smul,smul_dotProduct,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,
      sym_pair A h y w,dotProduct_comm w (A*ᵥy)] <;>ring_nf
    rw [sym_pair A h y w];ring
  rw [E]
  apply (((hasDerivAt_const (0:ℝ) (qWarp A y)).add ((hasDerivAt_id' (0:ℝ)).const_mul (2*((A*ᵥy)⬝ᵥw)))).add (((hasDerivAt_id' (0:ℝ)).pow 2).const_mul (qWarp A w))).congr_deriv
  norm_num

def dA (T:PMat ι)(y w:ι→ℝ):ℝ:=((T*ᵥy)⬝ᵥw)/(2*qWarp T y)
def dEll (T P:PMat ι)(y w:ι→ℝ):ℝ:=
    (2*((P*ᵥy)⬝ᵥw)-2*relativeWarp T P y*((T*ᵥy)⬝ᵥw))/qWarp T y
lemma actual_logwarp_jet (T:PMat ι)(hs:Tᵀ=T)(y w:ι→ℝ)(D:0<qWarp T y):
    HasDerivAt (fun s:ℝ=>log (qWarp T (y+s•w))/4) (dA T y w) 0:=by
  have H:=qRay T hs y w
  apply ((H.log (by simpa using D.ne')).div_const 4).congr_deriv
  simp [dA];ring
lemma actual_relative_jet (T P:PMat ι)(hs:Tᵀ=T)(ps:Pᵀ=P)(y w:ι→ℝ)(D:0<qWarp T y):
    HasDerivAt (fun s:ℝ=>relativeWarp T P (y+s•w)) (dEll T P y w) 0:=by
  apply ((qRay P ps y w).div (qRay T hs y w) (by simpa using D.ne')).congr_deriv
  simp [dEll,relativeWarp];field_simp [D.ne'] <;>ring

lemma actual_Q_scalar (T P:PMat ι)(hs:Tᵀ=T)(hn:T.det≠0)(y:ι→ℝ)(D:qWarp T y≠0):
  tangentQ T y*ᵥrrVec T P y=P*ᵥy-relativeWarp T P y•(T*ᵥy):=by
  unfold rrVec
  rw [Matrix.mulVec_mulVec,actual_tangentQ_times_inverse T hs hn y]
  unfold tiltP relativeWarp
  rw [Matrix.sub_mulVec,Matrix.one_mulVec,Matrix.smul_mulVec,Matrix.vecMulVec_mulVec]
  ext i
  simp only [op_smul_eq_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  change (P*ᵥy) i-(qWarp T y)⁻¹*(qWarp P y*(T*ᵥy) i)=(P*ᵥy) i-(qWarp P y/qWarp T y)*(T*ᵥy) i
  ring
lemma actual_Q_trace (T:PMat ι)(y:ι→ℝ):
  (tangentQ T y).trace=T.trace-rWarp T y:=by
  unfold tangentQ rWarp
  rw [Matrix.trace_sub,Matrix.trace_smul,Matrix.trace_vecMulVec,smul_eq_mul,div_eq_mul_inv]
  ring
/-- Original induced anisotropic Euclidean metric m on the sphere:
∇^m_U V=∂_U V+(U·V)TY/Δ. Applying this geometric normal
projection to the constant ambient variation −T^{-1}PT^{-1}
gives the following covariant derivative (standard induced
connection identity supplied as physical/geometric input). -/
def mDform (T P:PMat ι)(y U V W:ι→ℝ):ℝ:=
  ((U⬝ᵥV)*(rrVec T P y⬝ᵥW)+(U⬝ᵥW)*(rrVec T P y⬝ᵥV))/qWarp T y
def divM (T P:PMat ι)(y W:ι→ℝ)(E:Matrix ι κ ℝ):ℝ:=∑j,mDform T P y (E.col j) (E.col j) W
lemma col_trace (E:Matrix ι κ ℝ):
  (∑j:κ,E.col j⬝ᵥE.col j)=(E*Eᵀ).trace:=by
  unfold Matrix.col dotProduct Matrix.trace
  simp only [Matrix.diag,Matrix.mul_apply,Matrix.transpose_apply]
  rw [sum_comm]
lemma col_pair (E:Matrix ι κ ℝ)(u w:ι→ℝ):
  (∑j:κ,(E.col j⬝ᵥw)*(u⬝ᵥE.col j))=u⬝ᵥ((E*Eᵀ)*ᵥw):=by
  calc _=(Eᵀ*ᵥw)⬝ᵥ(Eᵀ*ᵥu):=by
         unfold dotProduct Matrix.mulVec Matrix.col
         simp only [Matrix.transpose_apply]
         apply sum_congr rfl;intro j _;congr 1
         apply sum_congr rfl;intro i _;ring
       _=_:=by rw [Matrix.dotProduct_transpose_mulVec,Matrix.mulVec_mulVec]
/-- E columns are m-orthonormal tangent frame vectors, hence their
ambient completeness EEᵀ=Q (prior verified tangent inverse). -/
lemma actual_divM (T P:PMat ι)(hs:Tᵀ=T)(hn:T.det≠0)(y W:ι→ℝ)(D:qWarp T y≠0)
    (E:Matrix ι κ ℝ)(frame:E*Eᵀ=tangentQ T y):
    divM T P y W E=((T.trace-rWarp T y)*(rrVec T P y⬝ᵥW)+(P*ᵥy)⬝ᵥW-relativeWarp T P y*((T*ᵥy)⬝ᵥW))/qWarp T y:=by
  unfold divM mDform
  rw [←sum_div,sum_add_distrib,←sum_mul,col_trace,col_pair,frame,actual_Q_trace]
  have Qs:=actual_Q_symmetric T hs y
  rw [←Qs,Matrix.dotProduct_transpose_mulVec,actual_Q_scalar T P hs hn y D]
  rw [dotProduct_sub,dotProduct_smul]
  simp only [smul_eq_mul,dotProduct_comm W]
  ring

def mBapply(T P:PMat ι)(y W:ι→ℝ):ι→ℝ:= -(tangentQ T y*T⁻¹*P*T⁻¹)*ᵥW
lemma actual_dA_shape (T P:PMat ι)(hs:Tᵀ=T)(ps:Pᵀ=P)(hn:T.det≠0)(y W:ι→ℝ)(D:qWarp T y≠0):
    dA T y (mBapply T P y W)=
      -((rrV T P y⬝ᵥW)-rWarp T y*(rrVec T P y⬝ᵥW))/(2*qWarp T y):=by
  have ts:(T⁻¹)ᵀ=T⁻¹:=by rw [Matrix.transpose_nonsing_inv,hs]
  let v:=P*ᵥ(T⁻¹*ᵥW)
  have H(z:ι→ℝ):z⬝ᵥv=rrVec T P z⬝ᵥW:=by
    unfold v rrVec
    rw [sym_pair T⁻¹ ts (P*ᵥz) W,sym_pair P ps z (T⁻¹*ᵥW)]
  have E:mBapply T P y W= -(tiltP T y*ᵥv):=by
    unfold mBapply v
    rw [Matrix.neg_mulVec,←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec,actual_tangentQ_times_inverse T hs hn y]
  rw [E]
  unfold dA tiltP rWarp rrV
  rw [Matrix.sub_mulVec,Matrix.one_mulVec,Matrix.smul_mulVec,Matrix.vecMulVec_mulVec,dotProduct_neg,dotProduct_sub,
    dotProduct_smul,dotProduct_smul,H y,H (T*ᵥy)]
  simp only [smul_eq_mul]
  field_simp [D]
  simp only [op_smul_eq_mul]

/-- Original momentum constraint with zero shift, unit normal
√a^{-1}∂u, a=√Δ. Standard Codazzi and conformal-change formula:
2R_{uW}=div_m B_m−2dA(B_mW)−2ℓ dA(W)−dℓ(W); the outer4
slice contributes the genuine 4 dA factors and internal m has
conformal change h=L²exp(−2A)m (dim5), Tr B_m=ℓ. -/
def mixedRicci (T P:PMat ι)(y W:ι→ℝ)(E:Matrix ι κ ℝ):ℝ:=
 (divM T P y W E-2*dA T y (mBapply T P y W)-2*relativeWarp T P y*dA T y W-dEll T P y W)/2
theorem actual_mixed_Ricci_formula (T P:PMat ι)(hs:Tᵀ=T)(ps:Pᵀ=P)(hn:T.det≠0)
   (y W:ι→ℝ)(D:qWarp T y≠0)(E:Matrix ι κ ℝ)(frame:E*Eᵀ=tangentQ T y):
   mixedRicci T P y W E=((T.trace-2*rWarp T y)*(rrVec T P y⬝ᵥW)+(rrV T P y⬝ᵥW)-(P*ᵥy)⬝ᵥW)/(2*qWarp T y):=by
  unfold mixedRicci
  rw [actual_divM T P hs hn y W D E frame,actual_dA_shape T P hs ps hn y W D]
  unfold dA dEll
  field_simp [D] <;>ring

namespace RRSupport
abbrev Ix:=Fin 10
abbrev Label:=Fin 2⊕(Fin 5⊕Fin 5)
def ee(j:Fin 5):Finset Ix:=insert ⟨5+j.val,by omega⟩ {0,2,3,4}
def slot:Label→Finset Ix
 | .inl 0=>{0,1,2,3,4}
 | .inl 1=>{5,6,7,8,9}
 | .inr (.inl j)=>ee j
 | .inr (.inr j)=>univ\ee j
def ins(i:Ix)(S:Finset Ix):ℤ:=(-1)^((S.filter (fun j=>j < i)).card)
def weight(a b:Label):ℤ:=
  if (1:Ix)∈slot a ∧ (5:Ix)∈slot b ∧ (slot a).erase 1=(slot b).erase 5 then
    ins 1 ((slot a).erase 1)*ins 5 ((slot b).erase 5)*(if (0:Ix)∈(slot a).erase 1 then -1 else 1) else 0
/-- Aligned internal orthonormal direction 5. Exactly two supports
have common erased four-form slot, including Lorentz time sign. -/
lemma actual_overlap(a b:Label):weight a b=
  (if a=Sum.inl 0 ∧ b=Sum.inr (Sum.inl 0) then 1 else 0)+
  (if a=Sum.inr (Sum.inr 0) ∧ b=Sum.inl 1 then 1 else 0):=by
  exact (show ∀a b:Label,weight a b=
    (if a=Sum.inl 0 ∧ b=Sum.inr (Sum.inl 0) then 1 else 0)+
    (if a=Sum.inr (Sum.inr 0) ∧ b=Sum.inl 1 then 1 else 0) by decide) a b
def coeff(f:ℝ)(α:Fin 5→ℝ):Label→ℝ
 | .inl 0=> -f
 | .inl 1=> f
 | .inr (.inl j)=> -α j
 | .inr (.inr j)=>(-1:ℝ)^j.val*α j
def stress(f:ℝ)(α:Fin 5→ℝ):ℝ:=(1/4)*(∑a:Label,∑b:Label,coeff f α a*coeff f α b*(weight a b:ℝ))
theorem true_mixed_F5_stress(f:ℝ)(α:Fin 5→ℝ):stress f α=f*α 0/2:=by
  unfold stress
  simp_rw [actual_overlap,Int.cast_add,mul_add,sum_add_distrib]
  simp [mul_ite,ite_mul,coeff] <;>ring
end RRSupport
/-- Original background F5 physical coefficient f=(TrT−2r)/(L√a),
a=√Δ. Mixed scalar component L*a^-2*u·W after returning internal
orthonormal projection to W. Unit normal inverse conversion √a;
4!/96=1/4 and both true signed overlap terms above give fα/2. -/
lemma physical_rr_factor {a L:ℝ}(ap:0<a)(lp:0<L)(tr r z:ℝ):
    sqrt a*((tr-2*r)/(L*sqrt a)*(L*a⁻¹^2*z)/2)=(tr-2*r)*z/(2*a^2):=by
  field_simp [ap.ne',lp.ne',(sqrt_pos.mpr ap).ne'] <;>ring

def rrMixed(T P:PMat ι)(y W:ι→ℝ):ℝ:=
    (T.trace-2*rWarp T y)*(rrVec T P y⬝ᵥW)/(2*qWarp T y)
def comm(T P:PMat ι):PMat ι:=P*T-T*P
/-- True residual of the selected angular projection of original
mixed Einstein minus original selfdual five-form source. -/
theorem actual_mixed_residual(T P:PMat ι)(hs:Tᵀ=T)(ps:Pᵀ=P)(hn:T.det≠0)
   (y W:ι→ℝ)(D:qWarp T y≠0)(E:Matrix ι κ ℝ)(frame:E*Eᵀ=tangentQ T y):
   mixedRicci T P y W E-rrMixed T P y W=((T⁻¹*ᵥ(comm T P*ᵥy))⬝ᵥW)/(2*qWarp T y):=by
  rw [actual_mixed_Ricci_formula T P hs ps hn y W D E frame]
  have H:T⁻¹*ᵥ(T*ᵥ(P*ᵥy))=P*ᵥy:=by rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hn),Matrix.one_mulVec]
  have Q:(T⁻¹*ᵥ(comm T P*ᵥy))=rrV T P y-P*ᵥy := by
    unfold comm rrV rrVec
    rw [Matrix.sub_mulVec,Matrix.mulVec_sub]
    simp only [←Matrix.mulVec_mulVec,H]
  rw [Q,sub_dotProduct]
  unfold rrMixed
  ring
/-- No-gauge mixed constraint for all physical angular directions.
Inverse-positivity is the actual prior positive inverse theorem,
not a field-theory current hypothesis. Take W=[P,T]Y itself. -/
theorem noGauge_requires_commuting (T P:PMat ι)(hs:Tᵀ=T)(ps:Pᵀ=P)
 (pos:∀w:ι→ℝ,w≠0→0<w⬝ᵥ(T⁻¹*ᵥw))
 (equations:∀y W:ι→ℝ,y⬝ᵥy=1→y⬝ᵥW=0→(T⁻¹*ᵥ(comm T P*ᵥy))⬝ᵥW=0):P*T=T*P:=by
  have skewC:(comm T P)ᵀ= -comm T P:=by
    unfold comm;rw [Matrix.transpose_sub,Matrix.transpose_mul,Matrix.transpose_mul,hs,ps];abel
  have E(y:ι→ℝ):y⬝ᵥ(comm T P*ᵥy)=0:=by
    have H:=Matrix.dotProduct_transpose_mulVec (comm T P) y y
    rw [skewC,Matrix.neg_mulVec,dotProduct_neg] at H;linarith
  have Z(y:ι→ℝ)(hy:y⬝ᵥy=1):comm T P*ᵥy=0:=by
    have K:=equations y (comm T P*ᵥy) hy (E y)
    by_contra n
    have N:=pos _ n
    rw [dotProduct_comm] at K
    linarith
  have M:comm T P=0:=by
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [Matrix.zero_mulVec]
    apply Z
    simp [dotProduct,Pi.single_apply,mul_ite]
  exact sub_eq_zero.mp M
#print axioms actual_logwarp_jet
#print axioms actual_relative_jet
#print axioms actual_divM
#print axioms actual_mixed_Ricci_formula
#print axioms RRSupport.true_mixed_F5_stress
#print axioms actual_mixed_residual
#print axioms noGauge_requires_commuting
end AdS5CFT4.Moduli.ScalarMixedConstraint
