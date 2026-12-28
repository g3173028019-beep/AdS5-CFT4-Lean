import AdS5CFT4.SUSY.AdSDiracContinuousSource
/-! Separated Euclidean boundary response for arbitrary real Δ>2,
with the same normalized physical kernel and the genuine Clifford
slash of the boundary separation. Contact terms and renormalized
action normalization are not inferred from this separated limit. -/
noncomputable section
namespace AdS5CFT4.SUSY.SchurKK
open AdS5CFT4.Protected.Witten
open Matrix Finset Real Filter
open scoped Topology
def isolatedSpinResponse(a z:ℝ)(u:E4)(j k:Spin):ℂ:=
 -(spinSourceC (a+1/2):ℂ)*(((z^2+‖u‖^2)^(-a-1/2):ℝ):ℂ)*diracNumerator (spinPoint z u) j k
theorem isolatedSpinResponse_continuous(a:ℝ){u:E4}(hu:u≠0)(j k:Spin):
 Continuous (fun z:ℝ=>isolatedSpinResponse a z u j k):=by
 have D:∀z:ℝ,0<z^2+‖u‖^2:=fun z=>by positivity
 have A:Continuous (fun z:ℝ=>(z^2+‖u‖^2)^(-a-1/2)):=by
  apply (continuous_id.pow 2 |>.add continuous_const).rpow_const
  intro z;exact Or.inl (D z).ne'
 have B:Continuous (fun z:ℝ=>diracNumerator (spinPoint z u) j k):=by
  let c:ℂ:=∑i:Fin 4,(u i:ℂ)*(Γ i.succ*sourceProj) j k
  have E:Continuous (fun z:ℝ=>(z:ℂ)*(Γ 0*sourceProj) j k+c):=
   (Complex.continuous_ofReal.mul continuous_const).add continuous_const
  convert E using 1
  funext z
  rw [diracNumerator,point_slash,add_mul,Matrix.smul_mul,sum_mul]
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.sum_apply]
  simp_rw [Matrix.smul_mul,Matrix.smul_apply,smul_eq_mul]
  rfl
 exact (continuous_const.mul (Complex.continuous_ofReal.comp A)).mul B
theorem isolated_response_read(a:ℝ){z:ℝ}(hz:0<z)(u:E4)(j k:Spin):
 ((z^(-a):ℝ):ℂ)*normalizedSpinEntry a z u j k=isolatedSpinResponse a z u j k:=by
 unfold normalizedSpinEntry isolatedSpinResponse diracKernel
 rw [real_smul_mat,Matrix.smul_apply,kernelFactor,point_radius]
 change ((z^(-a):ℝ):ℂ)*(-(spinSourceC (a+1/2):ℂ)*
    (((z^a*(z^2+‖u‖^2)^(-a-1/2):ℝ):ℂ)*diracNumerator (spinPoint z u) j k))=_
 have E:((z^(-a):ℝ):ℂ)*((z^a:ℝ):ℂ)=1:=by
  exact_mod_cast (show z^(-a)*z^a=1 by rw [←Real.rpow_add hz,neg_add_cancel,rpow_zero])
 push_cast
 calc _=-(spinSourceC (a+1/2):ℂ)*(((z^(-a):ℝ):ℂ)*((z^a:ℝ):ℂ))*
       (((z^2+‖u‖^2)^(-a-1/2):ℝ):ℂ)*diracNumerator (spinPoint z u) j k:=by ring
      _=_:=by rw [E,mul_one]
theorem isolated_response_limit(a:ℝ){u:E4}(hu:u≠0)(j k:Spin):
 Tendsto (fun z:ℝ=>((z^(-a):ℝ):ℂ)*normalizedSpinEntry a z u j k) (𝓝[>] 0)
  (𝓝 (-(spinSourceC (a+1/2):ℂ)*((‖u‖^(-2*a-1):ℝ):ℂ)*
     (∑i:Fin 4,(u i:ℂ)*(Γ i.succ*sourceProj) j k))) :=by
 have E:isolatedSpinResponse a 0 u j k= -(spinSourceC (a+1/2):ℂ)*((‖u‖^(-2*a-1):ℝ):ℂ)*
     (∑i:Fin 4,(u i:ℂ)*(Γ i.succ*sourceProj) j k):=by
  unfold isolatedSpinResponse diracNumerator
  rw [point_slash]
  simp only [zero_pow (by decide:(2:ℕ)≠0),zero_add,Complex.ofReal_zero,zero_smul,sum_mul,Matrix.smul_mul,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  rw [←Real.rpow_two,←Real.rpow_mul (norm_nonneg u),show 2*(-a-1/2)=-2*a-1 by ring]
 rw [←E]
 apply ((isolatedSpinResponse_continuous a hu j k).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
 filter_upwards [self_mem_nhdsWithin] with z hz
 exact (isolated_response_read a hz u j k).symm
#print axioms isolated_response_read
#print axioms isolated_response_limit
end AdS5CFT4.SUSY.SchurKK
