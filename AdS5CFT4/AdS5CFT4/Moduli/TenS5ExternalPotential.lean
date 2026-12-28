import AdS5CFT4.Moduli.TenS5ScalarBianchiEuler
noncomputable section
namespace AdS5CFT4.Moduli.ExternalPotential
open Matrix Finset Real AdS5CFT4.Gauge.KKNonAbelian
open AdS5CFT4.Moduli.ScalarMixedConstraint
open AdS5CFT4.Moduli.ScalarBianchiEuler (potMat U actual_U_jet all_angular_iff_trace)
open scoped Matrix BigOperators
variable {ι κ:Type*}[Fintype ι][DecidableEq ι][Fintype κ][DecidableEq κ]
def sWarp(T:PMat ι)(y:ι→ℝ):ℝ:=((T*ᵥy)⬝ᵥ(T*ᵥ(T*ᵥy)))/qWarp T y
/-- Actual directional derivative of dA on ambient ray, A=log Δ/4. -/
lemma actual_dA_jet(T:PMat ι)(hs:Tᵀ=T)(y u w:ι→ℝ)(D:0<qWarp T y):
 HasDerivAt (fun s:ℝ=>dA T (y+s•u) w)
 (((T*ᵥu)⬝ᵥw)/(2*qWarp T y)-((T*ᵥy)⬝ᵥu)*((T*ᵥy)⬝ᵥw)/(qWarp T y)^2) 0:=by
 have E:(fun s:ℝ=>(T*ᵥ(y+s•u))⬝ᵥw)=fun s=> ((T*ᵥy)⬝ᵥw)+s*((T*ᵥu)⬝ᵥw):=by
   funext s;rw [Matrix.mulVec_add,Matrix.mulVec_smul,add_dotProduct,smul_dotProduct,smul_eq_mul]
 have N:HasDerivAt (fun s:ℝ=>(T*ᵥ(y+s•u))⬝ᵥw) ((T*ᵥu)⬝ᵥw) 0:=by
   rw [E]
   convert (hasDerivAt_const (0:ℝ) ((T*ᵥy)⬝ᵥw)).add ((hasDerivAt_id' (0:ℝ)).mul_const ((T*ᵥu)⬝ᵥw)) using 1 <;> simp [Pi.add_apply]
 unfold dA
 apply (N.div ((qRay T hs y u).const_mul 2) (by simpa using mul_ne_zero (by norm_num: (2:ℝ)≠0) D.ne')).congr_deriv
 simp only [zero_smul,add_zero]
 field_simp [D.ne'] <;>ring
/-- Hessian in induced m=T^-1|TS5, with standard induced connection
∇^m_U V=∂_U V+(U·V)TY/Δ explicitly geometric input. -/
def hessA(T:PMat ι)(y u w:ι→ℝ):ℝ:=deriv (fun s:ℝ=>dA T (y+s•u) w) 0-(u⬝ᵥw)*dA T y (T*ᵥy)/qWarp T y
lemma actual_hessA(T:PMat ι)(hs:Tᵀ=T)(y u w:ι→ℝ)(D:0<qWarp T y):
 hessA T y u w=((T*ᵥu)⬝ᵥw)/(2*qWarp T y)-((T*ᵥy)⬝ᵥu)*((T*ᵥy)⬝ᵥw)/(qWarp T y)^2-(u⬝ᵥw)*((T*ᵥy)⬝ᵥ(T*ᵥy))/(2*(qWarp T y)^2):=by
 unfold hessA
 rw [(actual_dA_jet T hs y u w D).deriv]
 unfold dA
 field_simp [D.ne'] <;>ring
lemma col_quad(T:PMat ι)(E:Matrix ι κ ℝ):
 (∑j:κ,(T*ᵥE.col j)⬝ᵥE.col j)=(T*(E*Eᵀ)).trace:=by
 calc _=(Eᵀ*(T*E)).trace:=by
        simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,Matrix.transpose_apply,dotProduct,Matrix.mulVec,Matrix.col]
        apply sum_congr rfl;intro j _
        apply sum_congr rfl;intro i _;rw [mul_comm]
      _=((T*E)*Eᵀ).trace:=Matrix.trace_mul_comm _ _
      _=_:=by rw [Matrix.mul_assoc]
lemma actual_trace_TQ(T:PMat ι)(y:ι→ℝ):
 (T*tangentQ T y).trace=(T*T).trace-sWarp T y:=by
 unfold tangentQ sWarp
 rw [Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_vecMulVec,Matrix.trace_sub,Matrix.trace_smul,Matrix.trace_vecMulVec,smul_eq_mul]
 rw [dotProduct_comm (T*ᵥ(T*ᵥy)) (T*ᵥy),div_eq_mul_inv]
 ring
lemma actual_square_TY(T:PMat ι)(y:ι→ℝ)(D:qWarp T y≠0):
 (T*ᵥy)⬝ᵥ(tangentQ T y*ᵥ(T*ᵥy))=qWarp T y*(sWarp T y-(rWarp T y)^2):=by
 unfold tangentQ sWarp rWarp
 rw [Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.vecMulVec_mulVec,dotProduct_sub,dotProduct_smul,dotProduct_smul]
 simp only [op_smul_eq_smul,smul_eq_mul]
 field_simp [D] <;>ring
lemma frame_square(T:PMat ι)(y:ι→ℝ)(D:qWarp T y≠0)(E:Matrix ι κ ℝ)(frame:E*Eᵀ=tangentQ T y):
 (∑j:κ,((T*ᵥy)⬝ᵥE.col j)^2)=qWarp T y*(sWarp T y-(rWarp T y)^2):=by
 have H:=col_pair E (T*ᵥy) (T*ᵥy)
 rw [frame,actual_square_TY T y D] at H
 simpa only [dotProduct_comm (T*ᵥy),pow_two] using H
def lapA(T:PMat ι)(y:ι→ℝ)(E:Matrix ι κ ℝ):ℝ:=∑j,hessA T y (E.col j) (E.col j)
def gradSq(T:PMat ι)(y:ι→ℝ)(E:Matrix ι κ ℝ):ℝ:=∑j,(dA T y (E.col j))^2
lemma actual_lapA(T:PMat ι)(hs:Tᵀ=T)(y:ι→ℝ)(D:0<qWarp T y)(E:Matrix ι κ ℝ)(frame:E*Eᵀ=tangentQ T y):
 qWarp T y*lapA T y E=(T*T).trace/2-3*sWarp T y/2+3*(rWarp T y)^2/2-T.trace*rWarp T y/2:=by
 unfold lapA
 simp_rw [actual_hessA T hs y _ _ D,←pow_two,sum_sub_distrib,←sum_div,←sum_mul]
 rw [col_quad,frame,actual_trace_TQ,frame_square T y D.ne' E frame,col_trace,frame,actual_Q_trace]
 unfold rWarp
 field_simp [D.ne'] <;>simp [pow_two] <;>ring
lemma actual_gradSq(T:PMat ι)(y:ι→ℝ)(D:0<qWarp T y)(E:Matrix ι κ ℝ)(frame:E*Eᵀ=tangentQ T y):
 qWarp T y*gradSq T y E=(sWarp T y-(rWarp T y)^2)/4:=by
 unfold gradSq dA
 simp_rw [div_pow,←sum_div]
 rw [frame_square T y D.ne' E frame]
 field_simp [D.ne'] <;>ring
/-- Original warped geometry, fixed exterior scalars/gauge=0:
G=e^{2A}g5+L²e^{-2A}m. Standard warped-product Ricci and
dimension-five conformal formula, and original pure background
selfdual F5 coefficient and trace-reversed source, are geometric
and physical premises. Off-shell in T, no Bianchi assumed. -/
theorem actual_external_requirement(T:PMat ι)(hs:Tᵀ=T)(y:ι→ℝ)(D:0<qWarp T y)(E:Matrix ι κ ℝ)(frame:E*Eᵀ=tangentQ T y)
 {a L:ℝ}(ap:0<a)(lp:0<L)(R5 R10:ℝ)
 (geom:a*R10=R5-qWarp T y/L^2*(lapA T y E+2*gradSq T y E))
 (rr:R10= -((T.trace-2*rWarp T y)/(L*sqrt a))^2/4):
 L^2*R5=(T*T).trace/2-T.trace^2/4-sWarp T y+T.trace*rWarp T y/2:=by
 have h1:=actual_lapA T hs y D E frame
 have h2:=actual_gradSq T y D E frame
 have H:a*R10= -(T.trace-2*rWarp T y)^2/(4*L^2):=by
   rw [rr,div_pow,mul_pow,sq_sqrt ap.le]
   field_simp [lp.ne',ap.ne'] <;>ring
 rw [H] at geom
 have G:L^2*R5= -(T.trace-2*rWarp T y)^2/4+qWarp T y*(lapA T y E+2*gradSq T y E):=by
   field_simp [lp.ne'] at geom
   linarith
 rw [G];linear_combination h1+2*h2
/-- Pure original electric F5 angular Bianchi at constant T. -/
lemma constant_Bianchi(T:PMat (Fin 6))(hs:Tᵀ=T):
 (∀y w:Fin 6→ℝ,y⬝ᵥy=1→y⬝ᵥw=0→ deriv (fun t:ℝ=>U T (y+t•w)) 0=0)↔∃c:ℝ,potMat T=c•1:=by
 simp_rw [(actual_U_jet T hs _ _).deriv,mul_eq_zero,show (2:ℝ)≠0 by norm_num,false_or]
 exact all_angular_iff_trace _
lemma critical_direction(T:PMat ι)(hs:Tᵀ=T)(y:ι→ℝ)(D:qWarp T y≠0)(c:ℝ)(K:potMat T=c•1):
 2*sWarp T y-T.trace*rWarp T y=c:=by
 let v:=T*ᵥy
 have H:=congrArg (fun M:PMat ι=>y⬝ᵥ(M*ᵥv)) K
 have E1:y⬝ᵥ((T*T)*ᵥv)=v⬝ᵥ(T*ᵥv):=by
   rw [←Matrix.mulVec_mulVec,←sym_pair T hs y (T*ᵥv)]
 have E2:y⬝ᵥ(T*ᵥv)=v⬝ᵥv:=by rw [←sym_pair T hs y v]
 unfold potMat at H
 rw [Matrix.sub_mulVec,dotProduct_sub,Matrix.smul_mulVec,Matrix.smul_mulVec,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul,E1,E2,Matrix.smul_mulVec,Matrix.one_mulVec,dotProduct_smul,smul_eq_mul] at H
 change 2*(v⬝ᵥ(T*ᵥv))-T.trace*(v⬝ᵥv)=c*qWarp T y at H
 unfold sWarp rWarp
 change 2*((v⬝ᵥ(T*ᵥv))/qWarp T y)-T.trace*((v⬝ᵥv)/qWarp T y)=c
 field_simp [D] <;>linarith
/-- Selected actual exterior curvature under constant-T Bianchi has
R5=V/3 at every angle; not the full internal Einstein system. -/
theorem actual_potential_readout(T:PMat (Fin 6))(hs:Tᵀ=T)(y:Fin 6→ℝ)(D:qWarp T y≠0)(L R5:ℝ)
 (bianchi:∀y w:Fin 6→ℝ,y⬝ᵥy=1→y⬝ᵥw=0→ deriv (fun t:ℝ=>U T (y+t•w)) 0=0)
 (read:L^2*R5=(T*T).trace/2-T.trace^2/4-sWarp T y+T.trace*rWarp T y/2):
 L^2*R5=(2*(T*T).trace-T.trace^2)/6:=by
 obtain ⟨c,hc⟩:=(constant_Bianchi T hs).mp bianchi
 have B:=critical_direction T hs y D c hc
 have C:=congrArg Matrix.trace hc
 unfold potMat at C
 simp only [Matrix.trace_sub,Matrix.trace_smul,smul_eq_mul,Matrix.trace_one,Fintype.card_fin,Nat.cast_ofNat] at C
 linear_combination read-B/2+C/12
#print axioms actual_dA_jet
#print axioms actual_hessA
#print axioms actual_lapA
#print axioms actual_gradSq
#print axioms actual_external_requirement
#print axioms actual_potential_readout
end AdS5CFT4.Moduli.ExternalPotential
