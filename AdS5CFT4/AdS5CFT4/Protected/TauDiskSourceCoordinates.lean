import AdS5CFT4.Protected.TauDiskCoordinates

/-! Independent source-coordinate normalization. The physical complex
axiodilaton source τ is related nonlinearly to the disk variable w,
so a separated four-source readout uses the *linear* Jacobian at
τ₀. Pointwise mixed derivatives of this local redefinition vanish for
disjoint source tangent directions (uv=0); coincident-source contact
terms must not be dropped in general. -/
noncomputable section
namespace AdS5CFT4.Protected.Tau.Disk
open Complex
def base (a b:ℝ):ℂ:=(a:ℂ)+Complex.I*(b:ℂ)
def lower (a b:ℝ):ℂ:=(a:ℂ)-Complex.I*(b:ℂ)
def inverseCayley(a b:ℝ)(τ:ℂ):ℂ:=(τ-base a b)/(τ-lower a b)
lemma denom_lower (a:ℝ){b:ℝ}(hb:0<b){τ:ℂ}(h:0<τ.im):
    τ-lower a b≠0:=by
  intro e;have J:=congrArg Complex.im e
  simp [lower,Complex.sub_im,Complex.mul_im] at J
  linarith
lemma diff_norm (a b:ℝ)(τ:ℂ):
    normSq (τ-lower a b)-normSq (τ-base a b)=4*b*τ.im:=by
  simp [base,lower,Complex.normSq_apply,Complex.add_re,Complex.add_im,
       Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im]
  ring
theorem actual_inverse_disk (a:ℝ){b:ℝ}(hb:0<b){τ:ℂ}(h:0<τ.im):
    normSq (inverseCayley a b τ)<1:=by
  rw [inverseCayley,normSq_div]
  apply (div_lt_one (normSq_pos.mpr (denom_lower a hb h))).mpr
  linarith [diff_norm a b τ,mul_pos hb h]
theorem actual_inverse (a:ℝ){b:ℝ}(hb:0<b){τ:ℂ}(h:0<τ.im):
    cayley a b (inverseCayley a b τ)=τ:=by
  have D:=denom_lower a hb h
  have E:=disk_den (actual_inverse_disk a hb h)
  unfold cayley inverseCayley base lower at *
  field_simp [D,E]
  ring
theorem reverse_inverse (a:ℝ){b:ℝ}(hb:0<b){w:ℂ}(h:normSq w<1):
    inverseCayley a b (cayley a b w)=w:=by
  have D:=disk_den h
  have E:=denom_lower a hb (upper_half a hb h)
  unfold inverseCayley cayley base lower at *
  have B:(b:ℂ)≠0:=by exact_mod_cast hb.ne'
  field_simp [D,E,B,Complex.I_ne_zero]
  ring_nf
  field_simp [B,Complex.I_ne_zero] <;>ring
def invJac(a b:ℝ)(τ:ℂ):ℂ:=2*Complex.I*(b:ℂ)/(τ-lower a b)^2
theorem actual_source_derivative (a:ℝ){b:ℝ}(hb:0<b){τ:ℂ}(h:0<τ.im):
    HasDerivAt (inverseCayley a b) (invJac a b τ) τ:=by
  have D:=denom_lower a hb h
  have U:=(hasDerivAt_id' τ).sub_const (base a b)
  have V:=(hasDerivAt_id' τ).sub_const (lower a b)
  unfold inverseCayley invJac
  convert U.fun_div V D using 1
  unfold base lower
  field_simp [D]
  ring
lemma vacuum_jac(a:ℝ){b:ℝ}(hb:0<b):invJac a b (base a b)=1/(2*Complex.I*(b:ℂ)):=by
  unfold invJac base lower
  have D:(b:ℂ)≠0:=by exact_mod_cast hb.ne'
  have E:Complex.I≠0:=Complex.I_ne_zero
  field_simp [D,E]
  ring
theorem four_linear_legs(a:ℝ){b:ℝ}(hb:0<b):
    normSq (invJac a b (base a b))^2=1/(16*b^4):=by
  rw [vacuum_jac a hb,normSq_div,map_one,normSq_mul,normSq_mul]
  norm_num [Complex.normSq_apply]
  ring
/-- Genuine mixed local source derivative. If the two source profiles
have disjoint supports, at every point u*v=0; only coincident source
variations see this nonlinear-field-redefinition term. -/
theorem mixed_local_source (a:ℝ){b:ℝ}(hb:0<b){τ:ℂ}(h:0<τ.im)(u v:ℂ):
   HasDerivAt (fun s:ℂ=>invJac a b (τ+s*u)*v)
     (-4*Complex.I*(b:ℂ)*u*v/(τ-lower a b)^3) 0:=by
  have D:=denom_lower a hb h
  have H:HasDerivAt (fun s:ℂ=>τ+s*u-lower a b) u 0:=by
    convert (((hasDerivAt_id' (0:ℂ)).mul_const u).const_add τ).sub_const (lower a b) using 1 <;>simp
  have J:=((hasDerivAt_const (0:ℂ) (2*Complex.I*(b:ℂ))).fun_div (H.pow 2)
      (by simp [D])).mul_const v
  unfold invJac
  convert J using 1
  simp only [Pi.pow_apply,zero_mul,add_zero,Nat.cast_ofNat,pow_one,Nat.reduceSub,zero_mul,zero_sub]
  field_simp [D]
  ring
theorem disjoint_local_sources (a:ℝ){b:ℝ}(hb:0<b){τ:ℂ}(h:0<τ.im)(u v:ℂ)(H:u*v=0):
    HasDerivAt (fun s:ℂ=>invJac a b (τ+s*u)*v) 0 0:=by
  convert mixed_local_source a hb h u v using 1
  rw [show -4*Complex.I*(b:ℂ)*u*v=(-4*Complex.I*(b:ℂ))*(u*v) by ring,H,mul_zero,zero_div]
#print axioms actual_inverse
#print axioms four_linear_legs
#print axioms disjoint_local_sources
end AdS5CFT4.Protected.Tau.Disk
