import AdS5CFT4.Protected.TensorSourceInversion
import AdS5CFT4.Protected.TensorSourceMass
import AdS5CFT4.Protected.ProcaSourceBoundary
import Mathlib.Analysis.Calculus.ContDiff.Deriv
/-! Selected 01 component of the true spin-two Green-function tensor.
The TT frame normal branch is z^(n+4), non-normalizable frame branch
z^(−n). Their weighted Wronskian gives the canonical derivative
kinetic response 2(n+2) CΔ, not a fitted stress-tensor coefficient.
Only the indicated polarization and given AF quadratic tensor action. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.TensorSource
open Real MeasureTheory Filter Set VectorExchange
open scoped Topology
def lens(n:ℕ)(z:ℝ)(u a:E4):ℝ:=lower n (normC (n+4)) (coord 0 a) (1:MaxwellSource.Five) 2 (coord z u) 1 2
lemma dilation(n:ℕ){z:ℝ}(hz:0<z)(u a:E4):
 z^(n+2)*lens n z u a=z⁻¹^4*profile (n+4) (z⁻¹ • (u-a)):=by
 have D:0<z^2+‖u-a‖^2:=by positivity
 have e:1+(z⁻¹*‖u-a‖)^2=(z^2+‖u-a‖^2)/z^2:=by field_simp [hz.ne'] <;>ring
 unfold lens lower reflectAt profile inversion MaxwellSource.eta MaxwellSource.scalar
 -- This source uses actual tangent indices 1,2 corresponding to 0,1.
 have i1:(1:MaxwellSource.Five)=(0:Fin 4).succ:=rfl
 have i2:(2:MaxwellSource.Five)=(1:Fin 4).succ:=rfl
 rw [i1,i2]
 simp only [coord0,coordS,qcoord,sub_zero,del_self,del,Fin.succ_inj,dist_eq_norm,PiLp.smul_apply,PiLp.sub_apply,smul_eq_mul,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hz).le]
 norm_num
 rw [e];simp only [pow_add,div_pow]
 field_simp [hz.ne',D.ne'] <;>ring
lemma convolve(n:ℕ){z:ℝ}(hz:0<z)(x:E4)(f:E4→ℝ):
 (∫ a:E4,z^(n+2)*lens n z x a*f a)=(∫ v:E4,profile (n+4) v*f (x-z • v)):=by
 let F:=fun v:E4=>profile (n+4) v*f (x-z • v)
 have e (a:E4):z^(n+2)*lens n z x a*f a=z⁻¹^4*F (z⁻¹ • (x-a)):=by
   rw [dilation n hz];unfold F;rw [smul_smul,mul_inv_cancel₀ hz.ne',one_smul,sub_sub_cancel];ring
 simp_rw [e];rw [integral_const_mul,integral_sub_left_eq_self (fun v=>F (z⁻¹ • v)) volume x,
    Measure.integral_comp_inv_smul_of_nonneg volume F hz.le,show Module.finrank ℝ E4=4 by simp [E4,E],smul_eq_mul]
 field_simp [hz.ne'] <;>rfl
theorem identified_source(n:ℕ)(x:E4){f:E4→ℝ}(h:Continuous f){M:ℝ}(bd:∀u,‖f u‖≤M):
 Tendsto (fun z=>∫ a:E4,z^(n+2)*lens n z x a*f a) (𝓝[>] (0:ℝ)) (𝓝 (f x)):=by
 have hp:2<((n+4:ℕ):ℝ):=by push_cast;linarith [Nat.cast_nonneg (α:=ℝ) n]
 have C:Continuous (fun z:ℝ=>∫ v:E4,profile (n+4) v*f (x-z • v)):=by
   apply continuous_iff_continuousAt.mpr;intro z
   apply continuousAt_of_dominated (bound:=fun v=>‖profile (n+4) v‖*M)
   · exact Eventually.of_forall fun t=>(profileL1 hp).aestronglyMeasurable.mul (h.comp (by fun_prop:Continuous (fun v:E4=>x-t • v))).aestronglyMeasurable
   · exact Eventually.of_forall fun t=>Eventually.of_forall fun v=>by rw [norm_mul];exact mul_le_mul_of_nonneg_left (bd _) (norm_nonneg _)
   · exact (profileL1 hp).norm.mul_const M
   · exact Eventually.of_forall fun v=>by fun_prop
 have V:(∫ v:E4,profile (n+4) v*f (x-(0:ℝ) • v))=f x:=by simp only [zero_smul,sub_zero,integral_mul_const,tensor_source_mass hp,one_mul]
 rw [←V];apply (C.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
 filter_upwards [self_mem_nhdsWithin] with z hz;exact (convolve n hz x f).symm
def shape(n:ℕ)(u a:E4)(z:ℝ):ℝ:=normC (n+4)/(Q (coord z u) (coord 0 a))^(n+4)*
 (reflectAt (coord z u) (coord 0 a) 1 1*reflectAt (coord z u) (coord 0 a) 2 2+
  reflectAt (coord z u) (coord 0 a) 1 2*reflectAt (coord z u) (coord 0 a) 2 1)
def frame(n:ℕ)(u a:E4)(z:ℝ):ℝ:=z^2*lens n z u a
lemma frame_shape(n:ℕ)(u a:E4)(z:ℝ):frame n u a z=z^(n+4)*shape n u a z:=by
 unfold frame lens lower shape;simp only [coord0,pow_add];ring
lemma shape_smooth(n:ℕ){u a:E4}(ab:u≠a):ContDiff ℝ 1 (shape n u a):=by
 unfold shape reflectAt
 have i1:(1:MaxwellSource.Five)=(0:Fin 4).succ:=rfl
 have i2:(2:MaxwellSource.Five)=(1:Fin 4).succ:=rfl
 rw [i1,i2]
 simp only [coord0,coordS,qcoord,sub_zero]
 have D(z:ℝ):0<z^2+dist u a^2:=add_pos_of_nonneg_of_pos (sq_nonneg z) (sq_pos_of_pos (dist_pos.mpr ab))
 fun_prop (disch:=first | exact fun z=>pow_ne_zero _ (D z).ne' | exact fun z=>(D z).ne' | positivity)
def flux(n:ℕ)(u a:E4)(z:ℝ):ℝ:=
 deriv (frame n u a) z/z^(n+3)+(n:ℝ)*frame n u a z/z^(n+4)
lemma flux_read(n:ℕ){u a:E4}(ab:u≠a){z:ℝ}(hz:0<z):
 flux n u a z=2*((n:ℝ)+2)*shape n u a z+z*deriv (shape n u a) z:=by
 have D:=((((hasDerivAt_id' z).pow (n+4))).mul (((shape_smooth n ab).differentiable (by norm_num)) z).hasDerivAt).deriv
 unfold flux
 have E:frame n u a=((fun y:ℝ=>y)^(n+4))*shape n u a:=by funext y;rw [frame_shape];rfl
 rw [E,D];simp only [Pi.mul_apply,Pi.pow_apply,id,show n+4-1=n+3 by omega,Nat.cast_add,Nat.cast_ofNat]
 simp only [pow_add]
 field_simp [hz.ne'] <;>ring
theorem separated_flux(n:ℕ){u a:E4}(ab:u≠a):
 Tendsto (flux n u a) (𝓝[>] (0:ℝ)) (𝓝 (2*((n:ℝ)+2)*shape n u a 0)):=by
 have C:=shape_smooth n ab
 have D:Continuous (deriv (shape n u a)) := C.continuous_deriv_one
 have T:=C.continuous
 have H:Continuous (fun z:ℝ=>2*((n:ℝ)+2)*shape n u a z+z*deriv (shape n u a) z):=by fun_prop
 have e:=H.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (α:=ℝ) (s:=Ioi 0) (a:=0))
 apply (by simpa using e: Tendsto (fun z:ℝ=>2*((n:ℝ)+2)*shape n u a z+z*deriv (shape n u a) z) (𝓝[>] (0:ℝ)) (𝓝 (2*((n:ℝ)+2)*shape n u a 0))).congr'
 filter_upwards [self_mem_nhdsWithin] with z hz;exact (flux_read n ab hz).symm
def I2(u a:E4)(i j:Idx):ℝ:=MaxwellSource.eta i j-2*(u i-a i)*(u j-a j)/dist u a^2
theorem boundary_tensor(n:ℕ){u a:E4}(ab:u≠a):
 shape n u a 0=normC (n+4)*(I2 u a 0 0*I2 u a 1 1+I2 u a 0 1*I2 u a 1 0)/dist u a^(2*(n+4)):=by
 unfold shape reflectAt I2 MaxwellSource.eta
 have i1:(1:MaxwellSource.Five)=(0:Fin 4).succ:=rfl
 have i2:(2:MaxwellSource.Five)=(1:Fin 4).succ:=rfl
 rw [i1,i2]
 simp only [coord0,coordS,qcoord,sub_zero,del,Fin.succ_inj]
 norm_num
 rw [←pow_mul];ring
def response(n:ℕ):ℝ:=2*((n:ℝ)+2)*normC (n+4)
theorem separated_component(n:ℕ){u a:E4}(ab:u≠a):
 Tendsto (flux n u a) (𝓝[>] (0:ℝ))
  (𝓝 (response n*(I2 u a 0 0*I2 u a 1 1+I2 u a 0 1*I2 u a 1 0)/dist u a^(2*(n+4)))):=by
 have H:=separated_flux n ab
 rw [boundary_tensor n ab] at H
 unfold response
 convert H using 2 <;>ring
end AdS5CFT4.Protected.Witten.TensorSource
#print axioms AdS5CFT4.Protected.Witten.TensorSource.identified_source
#print axioms AdS5CFT4.Protected.Witten.TensorSource.separated_flux
