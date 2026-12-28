import AdS5CFT4.Protected.TwoFormSourceMeasure
import AdS5CFT4.Protected.TwoFormSourceInversion
import AdS5CFT4.Protected.ProcaSourceBoundary
/-! Actual normalized two-form source as a Euclidean distribution for
every antisymmetric pair of indices, and its separated z^n response.
The IIB first-order canonical boundary action/chiral variational
normalization is kept as a gap; a second-order Wronskian is NOT
borrowed from the spin-two case. n>0 excludes the k=0 gauge branch. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.TwoFormSource
open Real MeasureTheory Filter Set VectorExchange MaxwellSource
open scoped Topology
def lens(n:ℕ)(z:ℝ)(u a:E4)(i j r s:Idx):ℝ:=
 lower n (normC (n+2)) (coord 0 a) r.succ s.succ (coord z u) i.succ j.succ
theorem dilation(n:ℕ){z:ℝ}(hz:0<z)(u a:E4)(i j r s:Idx):
 z^n*lens n z u a i j r s=z⁻¹^4*profile (n+2) i j r s (z⁻¹ • (u-a)):=by
 have D:0<z^2+‖u-a‖^2:=by positivity
 have e:1+(z⁻¹*‖u-a‖)^2=(z^2+‖u-a‖^2)/z^2:=by field_simp [hz.ne'] <;>ring
 unfold lens lower TensorSource.reflectAt profile raw reflector MaxwellSource.eta MaxwellSource.scalar
 simp only [coord0,coordS,qcoord,sub_zero,del,Fin.succ_inj,dist_eq_norm,PiLp.smul_apply,PiLp.sub_apply,smul_eq_mul,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hz).le]
 rw [e];simp only [pow_add,div_pow]
 field_simp [hz.ne',D.ne'] <;>ring
lemma convolve(n:ℕ){z:ℝ}(hz:0<z)(x:E4)(i j r s:Idx)(f:E4→ℝ):
 (∫ a:E4,z^n*lens n z x a i j r s*f a)=(∫ v:E4,profile (n+2) i j r s v*f (x-z • v)):=by
 let F:=fun v:E4=>profile (n+2) i j r s v*f (x-z • v)
 have e(a:E4):z^n*lens n z x a i j r s*f a=z⁻¹^4*F (z⁻¹ • (x-a)):=by
   rw [dilation n hz];unfold F;rw [smul_smul,mul_inv_cancel₀ hz.ne',one_smul,sub_sub_cancel];ring
 simp_rw [e];rw [integral_const_mul,integral_sub_left_eq_self (fun v=>F (z⁻¹ • v)) volume x,
    Measure.integral_comp_inv_smul_of_nonneg volume F hz.le,show Module.finrank ℝ E4=4 by simp [E4,E],smul_eq_mul]
 field_simp [hz.ne'] <;>rfl
theorem actual_source_limit(n:ℕ)(hn:0<n)(x:E4)(i j r s:Idx){f:E4→ℝ}(h:Continuous f){M:ℝ}(bd:∀u,‖f u‖≤M):
 Tendsto (fun z=>∫ a:E4,z^n*lens n z x a i j r s*f a) (𝓝[>] (0:ℝ)) (𝓝 (antiId i j r s*f x)):=by
 have hp:2<((n+2:ℕ):ℝ):=by exact_mod_cast (show 2<n+2 by omega)
 have C:Continuous (fun z:ℝ=>∫ v:E4,profile (n+2) i j r s v*f (x-z • v)):=by
   apply continuous_iff_continuousAt.mpr
   intro z
   apply continuousAt_of_dominated (bound:=fun v=>‖profile (n+2) i j r s v‖*M)
   · exact Eventually.of_forall fun t=>(profileL1 hp i j r s).aestronglyMeasurable.mul (h.comp (by fun_prop:Continuous (fun v:E4=>x-t • v))).aestronglyMeasurable
   · exact Eventually.of_forall fun t=>Eventually.of_forall fun v=>by rw [norm_mul];exact mul_le_mul_of_nonneg_left (bd _) (norm_nonneg _)
   · exact (profileL1 hp i j r s).norm.mul_const M
   · exact Eventually.of_forall fun v=>by fun_prop
 have V:(∫ v:E4,profile (n+2) i j r s v*f (x-(0:ℝ) • v))=antiId i j r s*f x:=by simp only [zero_smul,sub_zero,integral_mul_const,original_mass hp]
 rw [←V];apply (C.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
 filter_upwards [self_mem_nhdsWithin] with z hz;exact (convolve n hz x i j r s f).symm
def shape(n:ℕ)(u a:E4)(i j r s:Idx)(z:ℝ):ℝ:=normC (n+2)/(Q (coord z u) (coord 0 a))^(n+2)*
 (TensorSource.reflectAt (coord z u) (coord 0 a) i.succ r.succ*TensorSource.reflectAt (coord z u) (coord 0 a) j.succ s.succ-
  TensorSource.reflectAt (coord z u) (coord 0 a) i.succ s.succ*TensorSource.reflectAt (coord z u) (coord 0 a) j.succ r.succ)
lemma lens_shape(n:ℕ)(z:ℝ)(u a:E4)(i j r s:Idx):lens n z u a i j r s=z^n*shape n u a i j r s z:=by
 unfold lens lower shape;rw [coord0];ring
lemma shape_cont(n:ℕ){u a:E4}(ab:u≠a)(i j r s:Idx):
 Continuous (shape n u a i j r s):=by
 unfold shape TensorSource.reflectAt
 simp only [coord0,coordS,qcoord,sub_zero]
 have D(z:ℝ):0<z^2+dist u a^2:=add_pos_of_nonneg_of_pos (sq_nonneg z) (sq_pos_of_pos (dist_pos.mpr ab))
 fun_prop (disch:=first | exact fun z=>pow_ne_zero _ (D z).ne' | exact fun z=>(D z).ne' | positivity)
def bdyAnti(u a:E4)(i j r s:Idx):ℝ:=
 ProcaSource.inversionTensor u a i r*ProcaSource.inversionTensor u a j s-
 ProcaSource.inversionTensor u a i s*ProcaSource.inversionTensor u a j r
theorem boundary_tensor(n:ℕ){u a:E4}(ab:u≠a)(i j r s:Idx):
 shape n u a i j r s 0=normC (n+2)*bdyAnti u a i j r s/dist u a^(2*(n+2)):=by
 unfold shape bdyAnti ProcaSource.inversionTensor TensorSource.reflectAt MaxwellSource.eta
 simp only [coord0,coordS,qcoord,sub_zero,del,Fin.succ_inj]
 norm_num
 rw [←pow_mul];ring
/-- Well-defined separated coefficient of the *original field*,
with the actual inversion two-index tensor, not a claimed derivative
Wronskian or a fitted CFT two-point normalization. -/
theorem separated_response(n:ℕ){u a:E4}(ab:u≠a)(i j r s:Idx):
 Tendsto (fun z=>(z^n)⁻¹*lens n z u a i j r s) (𝓝[>] (0:ℝ))
 (𝓝 (normC (n+2)*bdyAnti u a i j r s/dist u a^(2*(n+2)))):=by
 rw [←boundary_tensor n ab]
 apply ((shape_cont n ab i j r s).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
 filter_upwards [self_mem_nhdsWithin] with z hz
 rw [lens_shape,←mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ hz.ne'),one_mul]
end AdS5CFT4.Protected.Witten.TwoFormSource
#print axioms AdS5CFT4.Protected.Witten.TwoFormSource.actual_source_limit
#print axioms AdS5CFT4.Protected.Witten.TwoFormSource.separated_response
