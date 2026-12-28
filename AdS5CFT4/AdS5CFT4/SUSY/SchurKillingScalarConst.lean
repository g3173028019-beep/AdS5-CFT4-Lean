import AdS5CFT4.SUSY.SchurKillingTenBilinear
/-! The AdS5 Dirac scalar of two actual Killing waves is independent
of all Poincare coordinates. The explicit half-projector algebra
cancels the x-dependent conformal contribution; not a statement
obtained by taking an arbitrary integration constant. -/
noncomputable section
open Matrix BigOperators Real
namespace AdS5CFT4.SUSY.IIBSpin
open SpinBilinear
lemma star_real_algebra(t:ℝ):star (algebraMap ℝ ℂ t)=algebraMap ℝ ℂ t:=by
 change star (t:ℂ)=(t:ℂ)
 simp
lemma lorentz_Hnull_plus(u v:V4)(hu:rGamma *ᵥ u=u)(hv:rGamma *ᵥ v=v):
 pair u v diracH=0:=by
 exact radial_Hnull u v 1 (Or.inl rfl) (by simpa using hu) (by simpa using hv)
lemma lorentz_Hnull_minus(u v:V4)(hu:rGamma *ᵥ u= -u)(hv:rGamma *ᵥ v= -v):
 pair u v diracH=0:=by
 exact radial_Hnull u v (-1) (Or.inr rfl) (by simpa using hu) (by simpa using hv)
lemma lower_seed_sum(a b:V4)(x:Boundary)(ha:rGamma *ᵥ a=a)(hb:rGamma *ᵥ b= -b):
 rGamma *ᵥ (b+bx x a)= -(b+bx x a):=by
 rw [Matrix.mulVec_add,hb,bx_flip x a ha,neg_add]
lemma Hwave_cross_read(a b c d:V4)(s t:ℝ):
 pair (s • a+t • b) (s • c+t • d) diracH=
 ((s:ℂ)*(s:ℂ))*pair a c diracH+
 ((s:ℂ)*(t:ℂ))*pair a d diracH+
 ((t:ℂ)*(s:ℂ))*pair b c diracH+
 ((t:ℂ)*(t:ℂ))*pair b d diracH:=by
 simp_rw [pair_left_add,pair_right_add,RCLike.real_smul_eq_coe_smul (K:=ℂ),
  pair_left_smul,pair_right_smul,star_real_algebra]
 simp only [show algebraMap ℝ ℂ s=(s:ℂ) from rfl,show algebraMap ℝ ℂ t=(t:ℂ) from rfl]
 ring
theorem constant_H_wave(a b c d:V4)(x:Boundary){z:ℝ}(hz:0<z)
 (ha:rGamma *ᵥ a=a)(hb:rGamma *ᵥ b= -b)
 (hc:rGamma *ᵥ c=c)(hd:rGamma *ᵥ d= -d):
 pair (wave a b x z) (wave c d x z) diracH=
 pair a d diracH+pair b c diracH:=by
 have A:=lorentz_Hnull_plus a c ha hc
 have B:=lorentz_Hnull_minus (b+bx x a) (d+bx x c)
     (lower_seed_sum a b x ha hb) (lower_seed_sum c d x hc hd)
 have E:(z^(1/2:ℝ))*(z^(-1/2:ℝ))=1:=by
  rw [←Real.rpow_add hz]
  norm_num
 have F:((z^(1/2:ℝ):ℝ):ℂ)*((z^(-1/2:ℝ):ℝ):ℂ)=1:=by exact_mod_cast E
 unfold wave
 rw [Hwave_cross_read,A,B,mul_zero,mul_zero,zero_add,add_zero,F,
     mul_comm ((z^(-1/2:ℝ):ℝ):ℂ) ((z^(1/2:ℝ):ℝ):ℂ),F,one_mul,one_mul,pair_right_add,pair_left_add]
 have S:=bx_Hskew x a c
 rw [S]
 ring
#print axioms constant_H_wave
end AdS5CFT4.SUSY.IIBSpin
