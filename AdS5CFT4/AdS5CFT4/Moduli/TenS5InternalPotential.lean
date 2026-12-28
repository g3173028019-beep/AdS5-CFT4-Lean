import AdS5CFT4.Moduli.TenS5ExternalPotential
noncomputable section
namespace AdS5CFT4.Moduli.InternalPotential
open Matrix Finset Real AdS5CFT4.Gauge.KKNonAbelian
open AdS5CFT4.Moduli.ScalarMixedConstraint AdS5CFT4.Moduli.ExternalPotential
open AdS5CFT4.Moduli.ScalarBianchiEuler (potMat U)
open scoped Matrix BigOperators
variable {ι κ:Type*}[Fintype ι][DecidableEq ι][Fintype κ][DecidableEq κ]
def mMetric(T:PMat ι)(u w:ι→ℝ):ℝ:=(T⁻¹*ᵥu)⬝ᵥw
/-- Induced ellipsoid curvature by the standard Gauss equation,
constant ambient metric, normal TY/√Δ and second form ±u·w/√Δ. -/
def gaussR(T:PMat ι)(y u v w z:ι→ℝ):ℝ:=
 ((u⬝ᵥw)*(v⬝ᵥz)-(u⬝ᵥz)*(v⬝ᵥw))/qWarp T y
def ricM(T:PMat ι)(y u w:ι→ℝ)(E:Matrix ι κ ℝ):ℝ:=∑j,gaussR T y (E.col j) u (E.col j) w
lemma actual_gauss_contraction(T:PMat ι)(y u w:ι→ℝ)(E:Matrix ι κ ℝ)(frame:E*Eᵀ=tangentQ T y):
 ricM T y u w E=((T.trace-rWarp T y)*(u⬝ᵥw)-u⬝ᵥ(tangentQ T y*ᵥw))/qWarp T y:=by
 unfold ricM gaussR
 rw [←sum_div,sum_sub_distrib,←sum_mul,col_trace,col_pair,frame,actual_Q_trace]
lemma actual_Q_pair(T:PMat ι)(hs:Tᵀ=T)(y u w:ι→ℝ):
 u⬝ᵥ(tangentQ T y*ᵥw)=(T*ᵥu)⬝ᵥw-((T*ᵥy)⬝ᵥu)*((T*ᵥy)⬝ᵥw)/qWarp T y:=by
 unfold tangentQ
 rw [Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.vecMulVec_mulVec,dotProduct_sub,dotProduct_smul,dotProduct_smul,op_smul_eq_smul,smul_eq_mul,smul_eq_mul,←sym_pair T hs u w,dotProduct_comm u (T*ᵥy)]
 ring
/-- Standard dimension-five warped/conformal Ricci geometric inputs:
Ric_h=Ric_m+3 Hess_m A+3 dA²+(Lap_m A−3|dA|²)m,
Hess_h A=Hess_m A+2dA²−|dA|²m.
Actual anisotropic cancellation for the tangent pair. -/
lemma actual_anisotropy(T:PMat ι)(hs:Tᵀ=T)(y u w:ι→ℝ)(D:0<qWarp T y)
 (E:Matrix ι κ ℝ)(frame:E*Eᵀ=tangentQ T y):
 qWarp T y*(ricM T y u w E-2*hessA T y u w-12*dA T y u*dA T y w)=T.trace*(u⬝ᵥw)-2*((T*ᵥu)⬝ᵥw):=by
 rw [actual_gauss_contraction T y u w E frame,actual_Q_pair T hs y u w,actual_hessA T hs y u w D]
 unfold dA rWarp
 field_simp [D.ne'] <;>ring
lemma rr_internal_scale {a L D:ℝ}(ap:0<a)(lp:0<L)(ha:a^2=D)(tr r m:ℝ):
 ((tr-2*r)/(L*sqrt a))^2/4*(L^2/a*m)=(tr-2*r)^2/(4*D)*m:=by
 rw [←ha,div_pow,mul_pow,sq_sqrt ap.le]
 field_simp [ap.ne',lp.ne'] <;>ring
def coeff(T:PMat ι)(y:ι→ℝ):ℝ:=(T*T).trace/2-T.trace^2/4-sWarp T y+T.trace*rWarp T y/2
/-- Off-shell all-internal angular Einstein residual, with original
warped conformal geometry and pure selfdual F5 physical source
+f²/4 times induced metric h supplied. -/
theorem actual_internal_residual(T:PMat ι)(hs:Tᵀ=T)(y u w:ι→ℝ)(D:0<qWarp T y)
 (E:Matrix ι κ ℝ)(frame:E*Eᵀ=tangentQ T y)
 {a L:ℝ}(ap:0<a)(lp:0<L)(ha:a^2=qWarp T y)(R10 S10:ℝ)
 (geom:R10=ricM T y u w E-2*hessA T y u w-12*dA T y u*dA T y w+(lapA T y E+2*gradSq T y E)*mMetric T u w)
 (rr:S10=((T.trace-2*rWarp T y)/(L*sqrt a))^2/4*(L^2/a*mMetric T u w)):
 qWarp T y*(R10-S10)=T.trace*(u⬝ᵥw)-2*((T*ᵥu)⬝ᵥw)+coeff T y*mMetric T u w:=by
 rw [geom,rr,rr_internal_scale ap lp ha]
 calc _ = qWarp T y*(ricM T y u w E-2*hessA T y u w-12*dA T y u*dA T y w)+
     (qWarp T y*lapA T y E+2*(qWarp T y*gradSq T y E)-(T.trace-2*rWarp T y)^2/4)*mMetric T u w:=by
       field_simp [D.ne'] <;>ring
      _ = _:=by
       rw [actual_anisotropy T hs y u w D E frame,actual_lapA T hs y D E frame,actual_gradSq T y D E frame]
       unfold coeff;ring
lemma actual_critical_metric(T:PMat ι)(hn:T.det≠0)(c:ℝ)(K:potMat T=c•1)(u w:ι→ℝ):
 2*((T*ᵥu)⬝ᵥw)-T.trace*(u⬝ᵥw)=c*mMetric T u w:=by
 have H:=congrArg (fun M:PMat ι=>M*T⁻¹) K
 unfold potMat at H
 rw [Matrix.sub_mul,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_assoc T T T⁻¹,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hn),mul_one,Matrix.smul_mul,one_mul] at H
 have E:=congrArg (fun M:PMat ι=>(M*ᵥu)⬝ᵥw) H
 simpa only [Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,sub_dotProduct,smul_dotProduct,smul_eq_mul,mMetric] using E
lemma actual_critical_coeff(T:PMat (Fin 6))(hs:Tᵀ=T)(y:Fin 6→ℝ)(D:qWarp T y≠0)(c:ℝ)(K:potMat T=c•1):
 coeff T y=c:=by
 have B:=critical_direction T hs y D c K
 have C:=congrArg Matrix.trace K
 unfold potMat at C
 simp only [Matrix.trace_sub,Matrix.trace_smul,smul_eq_mul,Matrix.trace_one,Fintype.card_fin,Nat.cast_ofNat] at C
 unfold coeff
 linear_combination C/4-B/2
/-- All angular tangent rows at constant T/no gauge obey original
pure-background F5 Bianchi; dynamic truncation remains separate. -/
theorem actual_internal_from_Bianchi(T:PMat (Fin 6))(hs:Tᵀ=T)(hn:T.det≠0)(y u w:Fin 6→ℝ)(D:0<qWarp T y)
 (E:Matrix (Fin 6) κ ℝ)(frame:E*Eᵀ=tangentQ T y)
 {a L:ℝ}(ap:0<a)(lp:0<L)(ha:a^2=qWarp T y)(R10 S10:ℝ)
 (geom:R10=ricM T y u w E-2*hessA T y u w-12*dA T y u*dA T y w+(lapA T y E+2*gradSq T y E)*mMetric T u w)
 (rr:S10=((T.trace-2*rWarp T y)/(L*sqrt a))^2/4*(L^2/a*mMetric T u w))
 (bianchi:∀y w:Fin 6→ℝ,y⬝ᵥy=1→y⬝ᵥw=0→ deriv (fun s:ℝ=>U T (y+s•w)) 0=0):R10=S10:=by
 obtain ⟨c,hc⟩:=(constant_Bianchi T hs).mp bianchi
 have H:=actual_internal_residual T hs y u w D E frame ap lp ha R10 S10 geom rr
 rw [actual_critical_coeff T hs y D.ne' c hc] at H
 have B:=actual_critical_metric T hn c hc u w
 have Z:qWarp T y*(R10-S10)=0:=by linarith
 exact sub_eq_zero.mp ((mul_eq_zero.mp Z).resolve_left D.ne')
#print axioms actual_gauss_contraction
#print axioms actual_anisotropy
#print axioms actual_internal_residual
#print axioms actual_critical_metric
#print axioms actual_critical_coeff
#print axioms actual_internal_from_Bianchi
end AdS5CFT4.Moduli.InternalPotential
