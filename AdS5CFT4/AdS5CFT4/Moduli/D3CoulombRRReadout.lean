import AdS5CFT4.Moduli.D3CoulombRadialJet
import AdS5CFT4.Moduli.D3PolarMagneticFrame

/-! Both independent radial slots of the canonical RR field, evaluated
on the genuine mode of the anisotropic warp: sphere-volume response
(k+4), mixed radial-angular response 1. Derivatives of the actual
source angular polynomial are allowed to vanish at a given pole. -/
noncomputable section
namespace AdS5CFT4.Moduli.Multipoles.Mode
open Real
open AdS5CFT4.Moduli.Multi
open scoped BigOperators Gradient
def pole(e:TowerFrame):FiveSphere:=⟨e 0,mem_sphere_zero_iff_norm.mpr (e.norm_eq_one _)⟩
def sphereProfile {K:ℕ}(P:Fin K→D3Transverse)(Q:Fin K→ℝ)(k:ℕ)(v:D3Transverse):ℝ:=
  (MvPolynomial.eval (Angular.position v) (Angular.total P Q k)).re

theorem angular_smooth (p:Angular.M):Differentiable ℝ (fun v:D3Transverse↦MvPolynomial.eval (Angular.position v) p) :=by
  induction p using MvPolynomial.induction_on with
  | C c => simpa only [MvPolynomial.eval_C] using (differentiable_const (c:=c))
  | add p q hp hq => simpa only [map_add] using hp.fun_add hq
  | mul_X p i hp =>
    simp only [map_mul,MvPolynomial.eval_X]
    have di:Differentiable ℝ (fun v:D3Transverse↦v i):=by simpa only [EuclideanSpace.coe_proj] using (EuclideanSpace.proj (𝕜:=ℝ) i).differentiable
    exact hp.fun_mul (Complex.ofRealCLM.differentiable.comp di)

theorem profile_smooth {K:ℕ}(P:Fin K→D3Transverse)(Q:Fin K→ℝ)(k:ℕ):
    Differentiable ℝ (sphereProfile P Q k):=Complex.reCLM.differentiable.comp (angular_smooth _)
theorem profile_at {K:ℕ}(P:Fin K→D3Transverse)(Q:Fin K→ℝ)(k:ℕ)(o:FiveSphere):
    sphereProfile P Q k o=(moment P Q (realDirection o) k).re :=by
  unfold sphereProfile; rw [Angular.total_eval];rfl

theorem warp_fderiv {r:ℝ}(hr:0<r)(o:FiveSphere)(v:D3Transverse)(C:ℝ)(k:ℕ)
    (Y:D3Transverse→ℝ)(hy:DifferentiableAt ℝ Y (o:D3Transverse)):
    fderiv ℝ (modeWarp C k Y) (r • (o:D3Transverse)) v=
      C/r^(k+5)*(-((k:ℝ)+4)*inner ℝ (o:D3Transverse) v*Y o+
        fderiv ℝ Y o (v-inner ℝ (o:D3Transverse) v • (o:D3Transverse))) :=by
  have n0:‖r • (o:D3Transverse)‖=r:=by simp [norm_smul,Real.norm_of_nonneg hr.le,norm_eq_of_mem_sphere]
  have nz:‖r • (o:D3Transverse)‖≠0:=by rw [n0];exact hr.ne'
  have eqn:‖r • (o:D3Transverse)‖⁻¹ • (r • (o:D3Transverse))=(o:D3Transverse):=by rw [n0,smul_smul,inv_mul_cancel₀ hr.ne',one_smul]
  have dn:DifferentiableAt ℝ (fun z:D3Transverse↦‖z‖) (r • (o:D3Transverse)):=
    (contDiffAt_norm (n:=1) ℝ (norm_ne_zero_iff.mp nz)).differentiableAt one_ne_zero
  let normMap (z:D3Transverse):=‖z‖⁻¹ • z
  have dnrm:DifferentiableAt ℝ normMap (r • (o:D3Transverse)):= (dn.inv nz).fun_smul differentiableAt_id
  have hyy:DifferentiableAt ℝ Y (normMap (r • (o:D3Transverse))):=by dsimp [normMap];rwa [eqn]
  have dc:DifferentiableAt ℝ (fun _:D3Transverse↦C) (r • (o:D3Transverse)):=differentiableAt_const _
  have dp:DifferentiableAt ℝ (fun z:D3Transverse↦‖z‖^(k+4)) (r • (o:D3Transverse)):=dn.pow _
  have di:=dp.inv (pow_ne_zero _ nz)
  have damp:DifferentiableAt ℝ (fun z:D3Transverse↦C/‖z‖^(k+4)) (r • (o:D3Transverse)):=by
    simpa only [div_eq_mul_inv,Pi.inv_apply] using dc.fun_mul di
  have dy:DifferentiableAt ℝ (modeWarp C k Y) (r • (o:D3Transverse)):=damp.fun_mul (hyy.comp _ dnrm)
  have line:HasDerivAt (path r o v) v 0:=by
    change HasDerivAt (fun t:ℝ↦r • (o:D3Transverse)+t • v) v 0
    simpa using (((hasDerivAt_id (0:ℝ)).smul_const v).const_add (r • (o:D3Transverse)))
  exact (dy.hasFDerivAt.comp_hasDerivAt_of_eq 0 line (by simp [path])).unique (mode_jet hr o v C k Y hy)

def magSlot (e:TowerFrame)(r:ℝ)(f:D3Transverse→ℝ)(i:Fin 6):ℝ:=
  -(vol6.curryLeft (fun j↦gradient f (r • e 0) j) (fun j:Fin 5↦radialWeight r (i.succAbove j) • rows e (i.succAbove j)))

theorem sphere_slot {r:ℝ}(hr:0<r)(e:TowerFrame)(oe:(rows e).det=1)(C:ℝ)(k:ℕ)
    (Y:D3Transverse→ℝ)(hy:DifferentiableAt ℝ Y (e 0)):
    magSlot e r (modeWarp C k Y) 0=(k+4:ℝ)*C/r^k*Y (e 0) :=by
  rw [magSlot,gradient_frame_F5 _ oe]
  have dy:=warp_fderiv hr (pole e) (e 0) C k Y hy
  simp only [pole] at dy
  rw [dy]
  simp only [pole,e.inner_eq_one,one_smul,sub_self,map_zero,add_zero,pow_zero,if_true]
  simp only [pow_add,Fin.val_zero,pow_zero]; field_simp <;> ring

theorem mixed_slot {r:ℝ}(hr:0<r)(e:TowerFrame)(oe:(rows e).det=1)(C:ℝ)(k:ℕ)
    (Y:D3Transverse→ℝ)(hy:DifferentiableAt ℝ Y (e 0)){i:Fin 6}(hi:i≠0):
    magSlot e r (modeWarp C k Y) i=
      -((-1:ℝ)^i.val)*C/r^(k+1)*fderiv ℝ Y (e 0) (e i) :=by
  rw [magSlot,gradient_frame_F5 _ oe]
  have dy:=warp_fderiv hr (pole e) (e i) C k Y hy
  simp only [pole] at dy
  rw [dy]
  simp only [pole,e.inner_eq_zero hi.symm,zero_smul,sub_zero,mul_zero,zero_mul,zero_add,if_neg hi]
  simp only [pow_add,Fin.val_zero,pow_zero]; field_simp <;> ring

#print axioms sphere_slot
#print axioms mixed_slot
end AdS5CFT4.Moduli.Multipoles.Mode
