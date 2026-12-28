import AdS5CFT4.Localization.EllipsoidLogKernel
import AdS5CFT4.Localization.EllipsoidMassJet
/-! # Selected true perturbative squashing/mass derivative relation
In the logarithmic squashing coordinate s=log b, the original
paired Upsilon spectral kernel admits an exact decomposition
whose two smooth numerator jets are derived independently.
All denominator derivatives at fourth order cancel in the
combination ∂s⁴+∂m⁴−6∂s²∂m²−4∂s², with ∂s²=∂m².
These are pointwise identities of the actual regulated spectral
kernel, for every w>0 and every real gap z, not a presumed
strong-coupling Ward identity. Unregulated integration and
instanton sectors require their own controls.
-/
open Real Finset
noncomputable section
namespace AdS5CFT4.Localization.EllipsoidSpectralWard
open EllipsoidLogKernel EllipsoidMassJet

def c(w:ℝ):ℝ:=2*exp (-2*w)/w
def h(w z:ℝ):ℝ:=cos (2*w*z)/w
def invDen(w s:ℝ):ℝ:=1/den s w
def base(w z:ℝ):ℝ:=c w-2*h w z
def realKernel(w z s m:ℝ):ℝ:=
  c w*(cosh s^2+m^2)-h w z*invDen w s*(cosh (2*w*cosh s)-cos (2*w*m))

theorem real_input(w z s m:ℝ):
    (realKernel w z s m:ℂ)=original s w z m:=by
  rw [actual_kernel]
  unfold realKernel c h invDen kernel
  push_cast
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem decomposition {w:ℝ}(W:0<w)(z s m:ℝ):
    realKernel w z s m=base w z+c w*(R s+m^2)-h w z*invDen w s*(A (2*w) s+M (2*w) m):=by
  unfold realKernel base R A M
  have D:=den_identity s w
  have E:cosh (2*w*cosh s)-cos (2*w*m)=
      2*den s w+(cosh (2*w*sinh s)-1)+(1-cos (2*w*m)):=by linarith only [D]
  rw [E]
  unfold invDen
  field_simp [(den_pos W s).ne'] 
  linear_combination c w*den s w*(cosh_sq_sub_sinh_sq s)

theorem inv_smooth {w:ℝ}(W:0<w)(n:ℕ):ContDiff ℝ n (invDen w):=by
  unfold invDen den
  apply contDiff_const.div (by fun_prop)
  intro s
  exact (den_pos W s).ne'

theorem prod_second {w:ℝ}(W:0<w):
    iteratedDeriv 2 (fun s ↦invDen w s*A (2*w) s) 0=invDen w 0*(2*w)^2:=by
  rw [iteratedDeriv_fun_mul (inv_smooth W 2).contDiffAt (A_smooth (2*w) 2).contDiffAt]
  norm_num [sum_range_succ,iteratedDeriv_zero,A0,A_first,A_second]

theorem prod_fourth {w:ℝ}(W:0<w):
    iteratedDeriv 4 (fun s ↦invDen w s*A (2*w) s) 0=
      invDen w 0*(4*(2*w)^2+(2*w)^4)+6*iteratedDeriv 2 (invDen w) 0*(2*w)^2:=by
  rw [iteratedDeriv_fun_mul (inv_smooth W 4).contDiffAt (A_smooth (2*w) 4).contDiffAt]
  norm_num [sum_range_succ,iteratedDeriv_zero,A0,A_first,A_second,A_third,A_fourth,
    show Nat.choose 4 2=6 by decide]

theorem at_mass_zero {w:ℝ}(W:0<w)(z:ℝ):
    (fun s ↦realKernel w z s 0)=fun s ↦base w z+
      (c w*R s-h w z*(invDen w s*A (2*w) s)):=by
  funext s
  rw [decomposition W,M0,zero_pow (by decide : 2≠0),add_zero,add_zero]
  ring

theorem mass_form {w:ℝ}(W:0<w)(z s:ℝ):
    realKernel w z s=fun m ↦(base w z+c w*R s-h w z*invDen w s*A (2*w) s)+
        (c w*m^2-(h w z*invDen w s)*M (2*w) m):=by
  funext m
  rw [decomposition W]
  ring

theorem squashing_second {w:ℝ}(W:0<w)(z:ℝ):
    iteratedDeriv 2 (fun s ↦realKernel w z s 0) 0=
      2*c w-h w z*invDen w 0*(2*w)^2:=by
  rw [at_mass_zero W,iteratedDeriv_const_add (by decide :0<2)]
  have A0:ContDiffAt ℝ 2 (fun s ↦c w*R s) 0:=contDiffAt_const.mul (R_smooth 2).contDiffAt
  have B0:ContDiffAt ℝ 2 (fun s ↦h w z*(invDen w s*A (2*w) s)) 0:=
    contDiffAt_const.mul (((inv_smooth W 2).mul (A_smooth (2*w) 2)).contDiffAt)
  rw [iteratedDeriv_fun_sub A0 B0,iteratedDeriv_const_mul_field,iteratedDeriv_const_mul_field,R_second,prod_second W]
  ring

theorem squashing_fourth {w:ℝ}(W:0<w)(z:ℝ):
    iteratedDeriv 4 (fun s ↦realKernel w z s 0) 0=
      8*c w-h w z*(invDen w 0*(4*(2*w)^2+(2*w)^4)+6*iteratedDeriv 2 (invDen w) 0*(2*w)^2):=by
  rw [at_mass_zero W,iteratedDeriv_const_add (by decide :0<4)]
  have A0:ContDiffAt ℝ 4 (fun s ↦c w*R s) 0:=contDiffAt_const.mul (R_smooth 4).contDiffAt
  have B0:ContDiffAt ℝ 4 (fun s ↦h w z*(invDen w s*A (2*w) s)) 0:=
    contDiffAt_const.mul (((inv_smooth W 4).mul (A_smooth (2*w) 4)).contDiffAt)
  rw [iteratedDeriv_fun_sub A0 B0,iteratedDeriv_const_mul_field,iteratedDeriv_const_mul_field,R_fourth,prod_fourth W]
  ring

theorem mass_second {w:ℝ}(W:0<w)(z s:ℝ):
    iteratedDeriv 2 (realKernel w z s) 0=2*c w-h w z*invDen w s*(2*w)^2:=by
  rw [mass_form W,iteratedDeriv_const_add (by decide :0<2)]
  have A0:ContDiffAt ℝ 2 (fun m:ℝ ↦c w*m^2) 0:=by fun_prop
  have B0:ContDiffAt ℝ 2 (fun m ↦(h w z*invDen w s)*M (2*w) m) 0:=contDiffAt_const.mul (M_smooth (2*w) 2).contDiffAt
  rw [iteratedDeriv_fun_sub A0 B0,iteratedDeriv_const_mul_field,iteratedDeriv_const_mul_field,iteratedDeriv_fun_pow_zero,M_second]
  norm_num <;> ring

theorem mass_fourth {w:ℝ}(W:0<w)(z s:ℝ):
    iteratedDeriv 4 (realKernel w z s) 0=h w z*invDen w s*(2*w)^4:=by
  rw [mass_form W,iteratedDeriv_const_add (by decide :0<4)]
  have A0:ContDiffAt ℝ 4 (fun m:ℝ ↦c w*m^2) 0:=by fun_prop
  have B0:ContDiffAt ℝ 4 (fun m ↦(h w z*invDen w s)*M (2*w) m) 0:=contDiffAt_const.mul (M_smooth (2*w) 4).contDiffAt
  rw [iteratedDeriv_fun_sub A0 B0,iteratedDeriv_const_mul_field,iteratedDeriv_const_mul_field,iteratedDeriv_fun_pow_zero,M_fourth]
  norm_num <;> ring

theorem mixed {w:ℝ}(W:0<w)(z:ℝ):
    iteratedDeriv 2 (fun s ↦iteratedDeriv 2 (realKernel w z s) 0) 0=
      -h w z*iteratedDeriv 2 (invDen w) 0*(2*w)^2:=by
  simp_rw [mass_second W]
  rw [iteratedDeriv_const_sub (by decide :0<2),iteratedDeriv_neg,iteratedDeriv_mul_const_field,iteratedDeriv_const_mul_field]
  ring

theorem second_ward {w:ℝ}(W:0<w)(z:ℝ):
    iteratedDeriv 2 (fun s ↦realKernel w z s 0) 0=iteratedDeriv 2 (realKernel w z 0) 0:=by
  rw [squashing_second W,mass_second W]

theorem fourth_ward {w:ℝ}(W:0<w)(z:ℝ):
    iteratedDeriv 4 (fun s ↦realKernel w z s 0) 0+iteratedDeriv 4 (realKernel w z 0) 0-
      6*iteratedDeriv 2 (fun s ↦iteratedDeriv 2 (realKernel w z s) 0) 0-
      4*iteratedDeriv 2 (fun s ↦realKernel w z s 0) 0=0:=by
  rw [squashing_fourth W,mass_fourth W,mixed W,squashing_second W]
  ring

#print axioms second_ward
#print axioms fourth_ward
end AdS5CFT4.Localization.EllipsoidSpectralWard
