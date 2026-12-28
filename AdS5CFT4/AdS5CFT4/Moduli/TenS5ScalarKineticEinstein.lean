import AdS5CFT4.Gauge.KKNonlinearTFibreReadout
import Mathlib.Tactic
noncomputable section
namespace AdS5CFT4.Moduli.ScalarKineticEinstein
open Matrix Real Finset AdS5CFT4.Gauge.KKNonAbelian
open scoped Matrix BigOperators
variable {κ ι:Type*}[Fintype κ][DecidableEq κ][Fintype ι][DecidableEq ι]
/-- Original one-normal-coordinate connection and its ordinary
normal-coordinate derivative, in sparse component form. -/
def Γ (c:ℝ)(A B:PMat κ):Option κ→Option κ→Option κ→ℝ
 | none,none,none=>c
 | none,some i,some j=>A i j
 | some i,none,some j=>B i j
 | some i,some j,none=>B i j
 | _,_,_=>0
def dΓ (cd:ℝ)(Ad Bd:PMat κ)(a k i j:Option κ):ℝ:=if a=none then Γ cd Ad Bd k i j else 0
def ric (c cd:ℝ)(A B Ad Bd:PMat κ)(i j:Option κ):ℝ:=
 (∑k:Option κ,(dΓ cd Ad Bd k k i j-dΓ cd Ad Bd j k i k))+
 ∑k:Option κ,∑l:Option κ,(Γ c A B k k l*Γ c A B l i j-Γ c A B k j l*Γ c A B l i k)
lemma actual_normal_ricci(c cd:ℝ)(A B Ad Bd:PMat κ):
 ric c cd A B Ad Bd none none= -Bd.trace+c*B.trace-(B*B).trace:=by
  simp [ric,dΓ,Γ,Fintype.sum_option,Matrix.trace,Matrix.diag,Matrix.mul_apply,
    sum_add_distrib,sum_sub_distrib,sum_neg_distrib,mul_sum,sum_mul] <;>ring_nf
  simp_rw [show ∀ x:κ,B x x*c=c*B x x from fun x=>mul_comm _ _]
  ring
lemma actual_other_external_ricci(c cd:ℝ)(A B Ad Bd:PMat κ)(s:κ)
   (row:∀j,A s j=if j=s then -c else 0)(col:∀j,A j s=if j=s then -c else 0)
   (diagB:B s s=c)(diagAd:Ad s s= -cd):
   ric c cd A B Ad Bd (some s) (some s)= -cd+c^2-c*B.trace:=by
  simp [ric,dΓ,Γ,Fintype.sum_option,row,col,diagB,diagAd,Matrix.trace,Matrix.diag,
    sum_add_distrib,sum_sub_distrib,sum_neg_distrib,mul_sum,sum_mul,ite_mul,mul_ite] <;>ring_nf
  simp_rw [show ∀ x:κ,B x x*c=c*B x x from fun x=>mul_comm _ _]
/-- Genuine selected two external Ricci rows, before any scalar
field equations. Their raw difference already cancels second warp
jets because Tr B=c on the original unimodular scalar ansatz. -/
theorem actual_normal_difference(c cd:ℝ)(A B Ad Bd:PMat κ)(s:κ)
   (row:∀j,A s j=if j=s then -c else 0)(col:∀j,A j s=if j=s then -c else 0)
   (diagB:B s s=c)(diagAd:Ad s s= -cd)(tr:B.trace=c)(trd:Bd.trace=cd):
   ric c cd A B Ad Bd none none-ric c cd A B Ad Bd (some s) (some s)=c^2-(B*B).trace:=by
  rw [actual_normal_ricci,actual_other_external_ricci c cd A B Ad Bd s row col diagB diagAd,tr,trd];ring

def q2 (T P:PMat ι)(y:ι→ℝ):ℝ:=qWarp (P*T⁻¹*P) y/qWarp T y
def scalarSq (T P:PMat ι):ℝ:=(P*T⁻¹*(P*T⁻¹)).trace
def sliceB (ell:ℝ)(F:PMat (Fin 5)):PMat (Fin 4⊕Fin 5):=
  Matrix.fromBlocks ((ell/4)•(1:PMat (Fin 4))) 0 0 ((1/2:ℝ)•F)
/-- F is actual h^{-1}∂h, not counted with an extra normal. -/
lemma measured_slice_trace (ell:ℝ)(F:PMat (Fin 5))(h:F.trace= -(3/2)*ell):
    (sliceB ell F).trace=ell/4:=by
  simp [sliceB,Matrix.trace_fromBlocks,Matrix.trace_smul,Matrix.trace_one,smul_eq_mul,h];ring
lemma measured_slice_square (ell q p:ℝ)(F:PMat (Fin 5))
   (h:(F*F).trace=p-2*q+5*ell^2/4):
   (sliceB ell F*sliceB ell F).trace=(p-2*q+9*ell^2/4)/4:=by
  simp [sliceB,Matrix.fromBlocks_multiply,Matrix.trace_fromBlocks,Matrix.smul_mul,
    Matrix.mul_smul,smul_smul,Matrix.trace_smul,Matrix.trace_one,smul_eq_mul,h] <;>ring

theorem actual_tangent_shape (T P:PMat ι)(hs:Tᵀ=T)(hn:T.det≠0)(y:ι→ℝ)(h:qWarp T y≠0)
 (V:Matrix ι (Fin 5) ℝ)(ortho:Vᵀ*V=1)(proj:V*Vᵀ=1-vecMulVec y y)(tan:Vᵀ*ᵥy=0)
 (n:Fintype.card ι=6)(tr:(T⁻¹*P).trace=0):
 let B:=sliceB (relativeWarp T P y) (tangentDeformation T P y V)
 B.trace=relativeWarp T P y/4 ∧
 (B*B).trace=(scalarSq T P-2*q2 T P y+9*(relativeWarp T P y)^2/4)/4:=by
 dsimp
 have A:=actual_tangent_trace_pair T P hs hn y h V ortho proj tan
 have D:=actual_warped_fibre_trace T P hn y h tr
 have S:=actual_warped_fibre_square T P hn y h tr
 rw [n] at D S
 refine ⟨measured_slice_trace _ _ ?_,measured_slice_square _ _ _ _ ?_⟩
 · rw [A.1,D];push_cast;ring
 · rw [A.2,S];unfold q2 scalarSq;push_cast;ring

/-- Physical scalar term from original five-form Eq3: one-form
u=T^{-1}P Y tested in exact tangent inverse Q. -/
def rrVec (T P:PMat ι)(y:ι→ℝ):ι→ℝ:=T⁻¹*ᵥ(P*ᵥy)
lemma rrVec_T (T P:PMat ι)(hn:T.det≠0)(y:ι→ℝ):T*ᵥrrVec T P y=P*ᵥy:=by
 unfold rrVec;rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hn),Matrix.one_mulVec]
lemma actual_RR_ambient_norm(T P:PMat ι)(hs:Tᵀ=T)(ps:Pᵀ=P)(hn:T.det≠0)(y:ι→ℝ)(h:qWarp T y≠0):
 let u:=rrVec T P y
 u⬝ᵥ(tangentQ T y*ᵥu)=qWarp T y*(q2 T P y-(relativeWarp T P y)^2):=by
 dsimp
 let u:=rrVec T P y
 have H:T*ᵥu=P*ᵥy:=rrVec_T T P hn y
 have D:u⬝ᵥ(T*ᵥy)=qWarp P y:=by
   rw [←hs,Matrix.dotProduct_transpose_mulVec]
   rw [H];rfl
 have E:u⬝ᵥ(T*ᵥu)=qWarp (P*T⁻¹*P) y:=by
   rw [H,←ps,Matrix.dotProduct_transpose_mulVec,ps]
   unfold u rrVec qWarp
   simp only [Matrix.mulVec_mulVec,Matrix.mul_assoc]
 change u⬝ᵥ(tangentQ T y*ᵥu)=_
 unfold tangentQ
 rw [Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.vecMulVec_mulVec,dotProduct_sub,
     dotProduct_smul,dotProduct_smul,dotProduct_comm (T*ᵥy) u,D,E]
 unfold q2 relativeWarp
 simp only [smul_eq_mul]
 field_simp [h]
 change qWarp (P*T⁻¹*P) y*qWarp T y-qWarp P y*qWarp P y=qWarp (P*T⁻¹*P) y*qWarp T y-qWarp P y^2
 ring
lemma actual_RR_tangent_norm(T P:PMat ι)(hs:Tᵀ=T)(ps:Pᵀ=P)(hn:T.det≠0)(y:ι→ℝ)(h:qWarp T y≠0)
 (V:Matrix ι (Fin 5) ℝ)(ortho:Vᵀ*V=1)(proj:V*Vᵀ=1-vecMulVec y y)(tan:Vᵀ*ᵥy=0):
 let w:=Vᵀ*ᵥrrVec T P y
 w⬝ᵥ((Vᵀ*T⁻¹*V)⁻¹*ᵥw)=qWarp T y*(q2 T P y-(relativeWarp T P y)^2):=by
 dsimp
 let u:=rrVec T P y
 let Q:=tangentQ T y
 obtain ⟨qr,ql⟩:=actual_Q_restricted T hs y h V proj
 rw [actual_tangent_frame_inverse T hs hn y h V ortho proj tan]
 change (Vᵀ*ᵥu)⬝ᵥ((Vᵀ*Q*V)*ᵥ(Vᵀ*ᵥu))=_
 have E:Vᵀ*Q*V*Vᵀ=Vᵀ*Q:=by rw [Matrix.mul_assoc (Vᵀ*Q) V Vᵀ,Matrix.mul_assoc Vᵀ Q _,qr]
 have F:(Vᵀ*Q*V)*ᵥ(Vᵀ*ᵥu)=Vᵀ*ᵥ(Q*ᵥu):=by rw [Matrix.mulVec_mulVec,E,←Matrix.mulVec_mulVec]
 rw [F,Matrix.dotProduct_transpose_mulVec,Matrix.mulVec_mulVec]
 have J:=Matrix.dotProduct_transpose_mulVec ((V*Vᵀ)ᵀ) (Q*ᵥu) u
 rw [Matrix.transpose_transpose,Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.mulVec_mulVec,ql] at J
 rw [J]
 exact actual_RR_ambient_norm T P hs ps hn y h

lemma physical_rr_scale {a L:ℝ}(ap:0<a)(lp:0<L):
    (L*a⁻¹^2*(sqrt a/L))^2=a⁻¹^3:=by
  field_simp [ap.ne',lp.ne'];rw [sq_sqrt ap.le] <;>ring
/-- Readout of the true external Einstein (normal-minus-transverse)
scalar kinetic row. A, Ad and Bd are original sparse Christoffel
jets as in the independently measured normal block geometry. The
5d background/intrinsic contribution is b; rdiff is this selected
10d derivative-sector Ricci difference in multiplied-a units.
rrdiff is the actual mixed selfdual F5 Einstein source from the
previous full oriented stress theorem 1/2Σα_j², evaluated at the
new original warped coefficient. -/
theorem physical_scalar_kinetic_row (T P:PMat ι)(hs:Tᵀ=T)(ps:Pᵀ=P)(hn:T.det≠0)(y:ι→ℝ)
 (D:0<qWarp T y)(V:Matrix ι (Fin 5) ℝ)(ortho:Vᵀ*V=1)(proj:V*Vᵀ=1-vecMulVec y y)(tan:Vᵀ*ᵥy=0)
 (n:Fintype.card ι=6)(tr:(T⁻¹*P).trace=0)
 (A Ad Bd:PMat (Fin 4⊕Fin 5))(s:Fin 4⊕Fin 5)(cd:ℝ)
 (row:∀j,A s j=if j=s then -(relativeWarp T P y/4) else 0)
 (col:∀j,A j s=if j=s then -(relativeWarp T P y/4) else 0)
 (diagB:sliceB (relativeWarp T P y) (tangentDeformation T P y V) s s=relativeWarp T P y/4)
 (diagAd:Ad s s= -cd)(trd:Bd.trace=cd)
 {a L:ℝ}(ap:0<a)(lp:0<L)(ha:a^2=qWarp T y)
 (rrdiff b:ℝ)
 (stress:rrdiff=(1/2)*(L*a⁻¹^2*(sqrt a/L))^2*
   ((Vᵀ*ᵥrrVec T P y)⬝ᵥ((Vᵀ*T⁻¹*V)⁻¹*ᵥ(Vᵀ*ᵥrrVec T P y))))
 (ein:b+(ric (relativeWarp T P y/4) cd A (sliceB (relativeWarp T P y) (tangentDeformation T P y V)) Ad Bd none none-
   ric (relativeWarp T P y/4) cd A (sliceB (relativeWarp T P y) (tangentDeformation T P y V)) Ad Bd (some s) (some s))=a*rrdiff):
 b=scalarSq T P/4:=by
  obtain ⟨H,S⟩:=actual_tangent_shape T P hs hn y D.ne' V ortho proj tan n tr
  rw [actual_normal_difference _ _ _ _ _ _ s row col diagB diagAd H trd,S,stress,
      physical_rr_scale ap lp,actual_RR_tangent_norm T P hs ps hn y D.ne' V ortho proj tan,←ha] at ein
  have adj:a*(1/2)*(a⁻¹)^3*a^2=1/2 := by field_simp [ap.ne'] <;>ring
  have e2:a*((1/2)*(a⁻¹)^3*(a^2*(q2 T P y-(relativeWarp T P y)^2)))=(1/2)*(q2 T P y-(relativeWarp T P y)^2):=by
    calc _ = (a*(1/2)*(a⁻¹)^3*a^2)*(q2 T P y-(relativeWarp T P y)^2):=by ring
         _=_:=by rw [adj]
  rw [e2] at ein
  linarith
#print axioms actual_normal_difference
#print axioms actual_tangent_shape
#print axioms actual_RR_ambient_norm
#print axioms actual_RR_tangent_norm
#print axioms physical_scalar_kinetic_row
end AdS5CFT4.Moduli.ScalarKineticEinstein
