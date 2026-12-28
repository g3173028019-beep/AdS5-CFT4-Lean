import AdS5CFT4.SUSY.AdSDiracKernelEquation
import AdS5CFT4.SUSY.AdSDiracContinuousMass
/-! Actual coordinate source recovery for a continuum of real masses.
The literal matrix kernel from the Dirac equation, not a prescribed
shape, dilates with four boundary dimensions and recovers P_-f.
The strict Δ>2 bound is the L¹ threshold used by this proof. -/
noncomputable section
namespace AdS5CFT4.SUSY.SchurKK
open AdS5CFT4.Protected.Witten
open Matrix Finset Real Filter MeasureTheory
open scoped Topology
def spinPoint(z:ℝ)(u:E4):EC:=Fin.cases z u
lemma point_radius(z:ℝ)(u:E4):radiusSq (spinPoint z u)=z^2+‖u‖^2:=by
 rw [radiusSq,Fin.sum_univ_succ,EuclideanSpace.real_norm_sq_eq]
 rfl
lemma point_slash(z:ℝ)(u:E4):eslash (spinPoint z u)=(z:ℂ) • Γ 0+∑i:Fin 4,(u i:ℂ) • Γ i.succ:=by
 rw [eslash,Fin.sum_univ_succ];rfl
theorem point_numerator_dilation{z:ℝ}(hz:0<z)(u:E4):
 diracNumerator (spinPoint z u)=(z:ℂ) • diracNumerator (spinPoint 1 (z⁻¹ • u)):=by
 unfold diracNumerator
 rw [←Matrix.smul_mul]
 congr 1
 rw [point_slash,point_slash,smul_add,smul_smul,smul_sum]
 simp only [Complex.ofReal_one,mul_one,PiLp.smul_apply,smul_eq_mul,Complex.ofReal_mul,Complex.ofReal_inv,smul_smul]
 have Z:(z:ℂ)≠0:=by exact_mod_cast hz.ne'
 simp [←mul_assoc,mul_inv_cancel₀ Z]
theorem source_shape_read(p:ℝ)(j k:Spin)(u:E4):
 spinSourceShape p j k u= -((spinSourceC p*kernelShape 4 p u:ℝ):ℂ)*diracNumerator (spinPoint 1 u) j k:=by
 unfold spinSourceShape diracNumerator oddSpinShape
 rw [point_slash,add_mul,sum_mul]
 simp only [Complex.ofReal_one,one_smul,Matrix.smul_mul,Matrix.add_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Complex.ofReal_mul]
 rw [neg_add,←Finset.sum_neg_distrib,mul_add,mul_sum]
 congr 1
 · ring
 · apply Finset.sum_congr rfl;intro i _;ring
theorem spinFactor_dilation(a:ℝ){z:ℝ}(hz:0<z)(u:E4):
 z^(a-4)*kernelFactor a (spinPoint z u)*z=(z⁻¹)^4*kernelShape 4 (a+1/2) (z⁻¹ • u):=by
 let D:=1+‖z⁻¹ • u‖^2
 have hd:0<D:=by unfold D;positivity
 have H:z^2+‖u‖^2=z^2*D:=by
  unfold D
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hz)]
  field_simp [hz.ne'] <;>ring
 have P:(z^2)^(-a-1/2)=z^(2*(-a-1/2):ℝ):=by
  rw [←Real.rpow_two,←Real.rpow_mul hz.le]
 unfold kernelFactor
 change z^(a-4)*(z^a*(radiusSq (spinPoint z u))^(-a-1/2))*z=_
 rw [point_radius,H,Real.mul_rpow (sq_nonneg z) hd.le,P]
 unfold kernelShape
 change z^(a-4)*(z^a*(z^(2*(-a-1/2):ℝ)*D^(-a-1/2)))*z=(z⁻¹)^4*D^(-(a+1/2))
 rw [show -(a+1/2)=-a-1/2 by ring]
 calc _=(z^(a-4)*z^a*z^(2*(-a-1/2):ℝ)*z^(1:ℝ))*D^(-a-1/2):=by rw [Real.rpow_one];ring
      _=_:=by
       rw [←Real.rpow_add hz,←Real.rpow_add hz,←Real.rpow_add hz,
         show a-4+a+2*(-a-1/2)+1=(-4:ℝ) by ring,Real.rpow_neg hz.le]
       rw [inv_pow]
       have Z:(z^(4:ℝ))=z^(4:ℕ):=by simpa only [Nat.cast_ofNat] using Real.rpow_natCast z 4
       rw [Z]
def normalizedSpinEntry(a z:ℝ)(u:E4)(j k:Spin):ℂ:=
 -(spinSourceC (a+1/2):ℂ)*diracKernel a (spinPoint z u) j k
theorem actual_spin_dilation(a:ℝ){z:ℝ}(hz:0<z)(u:E4)(j k:Spin):
 ((z^(a-4):ℝ):ℂ)*normalizedSpinEntry a z u j k=
 (((z⁻¹)^4:ℝ):ℂ)*spinSourceShape (a+1/2) j k (z⁻¹ • u):=by
 rw [normalizedSpinEntry,diracKernel,real_smul_mat,point_numerator_dilation hz,source_shape_read]
 simp only [Matrix.smul_apply,smul_eq_mul]
 have E:=congrArg (fun t:ℝ=>(t:ℂ)) (spinFactor_dilation a hz u)
 push_cast at E ⊢
 calc _=(- (spinSourceC (a+1/2):ℂ))*((z^(a-4):ℝ):ℂ)*(kernelFactor a (spinPoint z u):ℂ)*(z:ℂ)*diracNumerator (spinPoint 1 (z⁻¹ • u)) j k:=by ring
      _=_:=by
       rw [show - (spinSourceC (a+1/2):ℂ)*((z^(a-4):ℝ):ℂ)*(kernelFactor a (spinPoint z u):ℂ)*(z:ℂ)=
        -(spinSourceC (a+1/2):ℂ)*(((z^(a-4):ℝ):ℂ)*(kernelFactor a (spinPoint z u):ℂ)*(z:ℂ)) by ring,E]
       ring
theorem actual_spin_source{a:ℝ}(h:2<a)(j k:Spin)(x:E4){f:E4→ℝ}
 (hf:Continuous f){M:ℝ}(bd:∀u,‖f u‖≤M):
 Tendsto (fun z:ℝ=>∫y:E4,((z^(a-4):ℝ):ℂ)*normalizedSpinEntry a z (x-y) j k*(f y:ℂ))
   (𝓝[>] 0) (𝓝 (sourceProj j k*(f x:ℂ))) :=by
 apply (spinSourceShape_recovers (p:=a+1/2) (by linarith) j k x hf bd).congr'
 filter_upwards [self_mem_nhdsWithin] with z hz
 apply integral_congr_ae
 filter_upwards with y
 rw [actual_spin_dilation a hz]
#print axioms spinFactor_dilation
#print axioms actual_spin_dilation
#print axioms actual_spin_source
end AdS5CFT4.SUSY.SchurKK
