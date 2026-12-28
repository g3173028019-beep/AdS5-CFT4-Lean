import AdS5CFT4.SUSY.AdSKillingBilinearCoordinates
/-! Actual Lorentz slash identities in the Dirac bilinear. This
connects the two radial spinor chiralities and the same Clifford
symbol used in the independently derived special Kosmann lift. -/
noncomputable section
open Matrix BigOperators Real
namespace AdS5CFT4.SUSY.IIBSpin.Kosmann
open SpinBilinear
def slashB(x:Boundary):M:=gammaX (point x 0)
def xNorm(x:Boundary):ℝ:=qSquare (point x 0)
def traceX(x:Boundary)(a c:V4):ℂ:=∑i:Fin 4,(x i:ℂ)*aCurrent a c i.castSucc
lemma slashB_vec(x:Boundary)(v:V4):slashB x *ᵥ v=bx x v:=by
 rw [slashB,gammaX_point_vec,zero_smul,add_zero]
lemma slashB_adj(x:Boundary):(slashB x)ᴴ*diracH= -(diracH*slashB x):=by
 unfold slashB gammaX
 simp only [Matrix.conjTranspose_sum,Matrix.conjTranspose_smul,Complex.star_def,
   Complex.conj_ofReal,Finset.sum_mul,smul_mul_assoc,lower_adjoint,
   smul_neg,Finset.sum_neg_distrib,Finset.mul_sum,mul_smul_comm]
lemma slashB_square(x:Boundary):slashB x*slashB x=(xNorm x:ℂ) • (1:M):=
 gamma_square _
lemma slashB_triple(x:Boundary)(i:Fin 4):
 slashB x*gLower i.castSucc*slashB x=
   (2*(η i.castSucc:ℂ)*(x i:ℂ)) • slashB x-(xNorm x:ℂ) • gLower i.castSucc:=by
 have E:=gamma_swap i (point x 0)
 rw [point_x] at E
 change gLower i.castSucc*slashB x+slashB x*gLower i.castSucc=
       (2*(η i.castSucc:ℂ)*(x i:ℂ)) • (1:M) at E
 calc
  _=(gLower i.castSucc*slashB x+slashB x*gLower i.castSucc)*slashB x-
      gLower i.castSucc*(slashB x*slashB x):=by noncomm_ring
  _=_:=by rw [E,slashB_square,smul_mul_assoc,mul_smul_comm,one_mul,mul_one]
lemma current_slash_trace(x:Boundary)(a c:V4):
 pair a c (diracH*slashB x)=traceX x a c:=by
 unfold slashB gammaX
 rw [Fin.sum_univ_castSucc]
 simp only [point_x,show Fin.last 4=rid from rfl,point_rad,Complex.ofReal_zero,zero_smul,
    add_zero,Finset.mul_sum,mul_smul_comm,pair_sum,pair_smul,aCurrent,traceX]
lemma current_slash_two(x:Boundary)(i:Fin 4)(a c:V4):
 aCurrent (bx x a) (bx x c) i.castSucc=
 (xNorm x:ℂ)*aCurrent a c i.castSucc-2*(η i.castSucc:ℂ)*(x i:ℂ)*traceX x a c:=by
 rw [←slashB_vec,←slashB_vec,aCurrent,left_mul,right_mul]
 have H:(slashB x)ᴴ*(diracH*gLower i.castSucc)*slashB x=
    -(diracH*(slashB x*gLower i.castSucc*slashB x)):=by
  rw [←mul_assoc,slashB_adj]
  noncomm_ring
 rw [H,pair_neg,slashB_triple,mul_sub,mul_smul_comm,mul_smul_comm,pair_sub,pair_smul,pair_smul,current_slash_trace]
 unfold aCurrent
 ring
lemma flip_negative(i:Fin 4)(a:V4)(ha:rGamma *ᵥ a= -a):
 rGamma *ᵥ (gLower i.castSucc *ᵥ a)=gLower i.castSucc *ᵥ a:=by
 have E:rGamma*gLower i.castSucc= -(gLower i.castSucc*rGamma):=by rw [lower_anticomm _ (boundary_ne i),neg_neg]
 rw [Matrix.mulVec_mulVec,E,Matrix.neg_mulVec,←Matrix.mulVec_mulVec,ha,Matrix.mulVec_neg,neg_neg]
lemma current_plus_minus(u v:V4)(i:Fin 4)(hu:rGamma *ᵥ u=u)(hv:rGamma *ᵥ v= -v):
 aCurrent u v i.castSucc=0:=by
 rw [aCurrent,←right_mul]
 exact lorentz_Hnull_plus _ _ hu (flip_negative i v hv)
lemma current_minus_plus(u v:V4)(i:Fin 4)(hu:rGamma *ᵥ u= -u)(hv:rGamma *ᵥ v=v):
 aCurrent u v i.castSucc=0:=by
 rw [aCurrent,←right_mul]
 exact lorentz_Hnull_minus _ _ hu (flip_action i v hv)
lemma current_cross_scale(a b c d:V4)(s t:ℝ)(i:Fin 5):
 aCurrent (s • a+t • b) (s • c+t • d) i=
 ((s:ℂ)*(s:ℂ))*aCurrent a c i+
 ((s:ℂ)*(t:ℂ))*aCurrent a d i+
 ((t:ℂ)*(s:ℂ))*aCurrent b c i+
 ((t:ℂ)*(t:ℂ))*aCurrent b d i:=by
 unfold aCurrent
 simp_rw [pair_left_add,pair_right_add,RCLike.real_smul_eq_coe_smul (K:=ℂ),
    pair_left_smul,pair_right_smul,star_real_algebra]
 simp only [show algebraMap ℝ ℂ s=(s:ℂ) from rfl,show algebraMap ℝ ℂ t=(t:ℂ) from rfl]
 ring
lemma raw_K_boundary(a c:V4)(x:Boundary){z:ℝ}(hz:0<z)(i:Fin 4)
 (ha:rGamma *ᵥ a=a)(hc:rGamma *ᵥ c=c):
 rawField a 0 c 0 x z i.castSucc=
 (z:ℂ)*aCurrent a c i.castSucc+(1/(z:ℂ))*
    ((xNorm x:ℂ)*aCurrent a c i.castSucc-2*(η i.castSucc:ℂ)*(x i:ℂ)*traceX x a c):=by
 unfold rawField wave
 simp only [zero_add,current_cross_scale,current_plus_minus _ _ i ha (bx_flip x c hc),
    current_minus_plus _ _ i (bx_flip x a ha) hc,mul_zero,add_zero,
    rpow_pos_square hz,rpow_neg_square hz,current_slash_two]
lemma raw_K_radial(a c:V4)(x:Boundary){z:ℝ}(hz:0<z)
 (ha:rGamma *ᵥ a=a)(hc:rGamma *ᵥ c=c):
 rawField a 0 c 0 x z rid= -2*traceX x a c:=by
 unfold rawField wave
 simp only [zero_add,current_cross_scale,current_rad_plus _ _ ha hc,
   current_rad_minus _ _ (bx_flip x a ha) (bx_flip x c hc),mul_zero,add_zero,zero_add,
   rpow_pos_neg hz,mul_comm ((z^(-1/2:ℝ):ℝ):ℂ) ((z^(1/2:ℝ):ℝ):ℂ),one_mul]
 unfold aCurrent
 rw [lower_radial,←right_mul,←right_mul,bx_flip x c hc,hc]
 rw [←slashB_vec,←slashB_vec,
   show -(slashB x *ᵥ c)=(-1:ℂ) • (slashB x *ᵥ c) by ext i;simp]
 rw [pair_right_smul,right_mul,left_mul,slashB_adj,pair_neg,current_slash_trace]
 ring
#print axioms slashB_adj
#print axioms current_slash_two
#print axioms raw_K_boundary
#print axioms raw_K_radial
end AdS5CFT4.SUSY.IIBSpin.Kosmann
