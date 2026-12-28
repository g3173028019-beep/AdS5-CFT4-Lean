import AdS5CFT4.Perturbative.CircularQuasimomentum
/-! # Reconstructed physical spectral roots and charge residues of the
independently solved circular D3 string. The actual ordered transport is
already proved. Here identify its two spectral values, the signed pole
residues and the complex zero locus of its square-root radicand. -/
noncomputable section
namespace AdS5CFT4.Perturbative.CircularCurve
open Matrix Complex MagnonRep CircularString StringLax.Ordered Real Filter
open scoped BigOperators Topology Matrix.Norms.Operator
set_option backward.isDefEq.respectTransparency false
def eigenvector (ω m z e:ℝ):Fin 2→ℂ:=![(ω:ℂ),((e-m*z:ℝ):ℂ)]
theorem generator_eigen (ω m z e:ℝ) (H:e^2=ω^2+(m*z)^2):
    reduced ω m z *ᵥ eigenvector ω m z e=(I*(e:ℂ)) • eigenvector ω m z e:=by
  have K:(e:ℂ)^2=(ω:ℂ)^2+((m:ℂ)*(z:ℂ))^2:=by exact_mod_cast H
  funext j;fin_cases j <;>simp [reduced,gen,eigenvector,Matrix.mulVec,dotProduct,Fin.sum_univ_two] <;>
    push_cast <;>ring_nf <;>simp [K] <;>ring
theorem independent_vector (ω m z:ℝ) (W:ω≠0) {a b:ℂ}
    (H:a • eigenvector ω m z (mag ω m z)+b • eigenvector ω m z (-mag ω m z)=0):a=0∧b=0:=by
  have A:=congrFun H 0;have B:=congrFun H 1
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,eigenvector,Matrix.cons_val_zero,Matrix.cons_val_one,Pi.zero_apply] at A B
  have W':(ω:ℂ)≠0:=by exact_mod_cast W
  have S:a+b=0:=(mul_eq_zero.mp (show (a+b)*(ω:ℂ)=0 by linear_combination A)).resolve_right W'
  have D:mag ω m z≠0:=Real.sqrt_ne_zero'.mpr (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero W) (sq_nonneg _))
  have D':(mag ω m z:ℂ)≠0:=by exact_mod_cast D
  have K:a*(mag ω m z:ℂ)*2=0:=by push_cast at B;linear_combination B+((mag ω m z:ℂ)+(m:ℂ)*(z:ℂ))*S
  have V:a=0:=(mul_eq_zero.mp ((mul_eq_zero.mp K).resolve_right (by norm_num))).resolve_right D'
  exact ⟨V,by simpa [V] using S⟩
theorem measured_eigenplus (ω z:ℝ) (m:ℤ) (Z:1-z^2≠0) (N:mag ω m z≠0):
    T (field ω m z) (1:CircularCurve.Mat) (2*π) *ᵥ eigenvector ω m z (mag ω m z)=
      phase (-quasi ω m z) • eigenvector ω m z (mag ω m z):=by
  have H:mag ω m z^2=ω^2+(m*z)^2:=Real.sq_sqrt (by positivity)
  have R:rot (-((m:ℝ)*(2*π)))=1:=by simpa [←neg_mul,←Int.cast_neg] using (closedRot (-m))
  have Q:step z*mag ω m z*(2*π)=quasi ω m z:=by unfold quasi;ring
  rw [actual_transport _ _ _ Z N (by positivity),path,R,Matrix.one_mul,exponent,Q,sub_mulVec,
    smul_mulVec,one_mulVec,smul_mulVec,generator_eigen _ _ _ _ H]
  funext j
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Complex.real_smul,phase,Complex.exp_mul_I,
    Complex.cos_neg,Complex.sin_neg,←Complex.ofReal_cos,←Complex.ofReal_sin,Real.cos_neg,Real.sin_neg,Complex.ofReal_neg]
  push_cast;field_simp [show (mag ω m z:ℂ)≠0 by exact_mod_cast N] <;>ring
theorem measured_eigenminus (ω z:ℝ) (m:ℤ) (Z:1-z^2≠0) (N:mag ω m z≠0):
    T (field ω m z) (1:CircularCurve.Mat) (2*π) *ᵥ eigenvector ω m z (-mag ω m z)=
      phase (quasi ω m z) • eigenvector ω m z (-mag ω m z):=by
  have H:(-mag ω m z)^2=ω^2+(m*z)^2:=by rw [neg_sq];exact Real.sq_sqrt (by positivity)
  have R:rot (-((m:ℝ)*(2*π)))=1:=by simpa [←neg_mul,←Int.cast_neg] using (closedRot (-m))
  have Q:step z*mag ω m z*(2*π)=quasi ω m z:=by unfold quasi;ring
  rw [actual_transport _ _ _ Z N (by positivity),path,R,Matrix.one_mul,exponent,Q,sub_mulVec,
    smul_mulVec,one_mulVec,smul_mulVec,generator_eigen _ _ _ _ H]
  funext j
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Complex.real_smul,phase,Complex.exp_mul_I,
    ←Complex.ofReal_cos,←Complex.ofReal_sin,Complex.ofReal_neg]
  push_cast;field_simp [show (mag ω m z:ℂ)≠0 by exact_mod_cast N] <;>ring
theorem radicand_roots (ω m:ℝ) (M:m≠0) (z:ℂ):
    (ω:ℂ)^2+((m:ℂ)*z)^2=0 ↔ z=I*(ω:ℂ)/(m:ℂ) ∨ z= -I*(ω:ℂ)/(m:ℂ):=by
  have M':(m:ℂ)≠0:=by exact_mod_cast M
  have H:((m:ℂ)*z-I*(ω:ℂ))*((m:ℂ)*z+I*(ω:ℂ))=(ω:ℂ)^2+((m:ℂ)*z)^2:=by ring_nf;simp [I_sq] <;>ring
  rw [←H,mul_eq_zero]
  constructor
  · rintro (A|B)
    · left;apply (eq_div_iff M').2;linear_combination A
    · right;apply (eq_div_iff M').2;linear_combination B
  · rintro (rfl|rfl)
    · left;field_simp [M'] <;>ring
    · right;field_simp;ring
theorem slope_zero (ω m:ℝ) (W:0<ω):HasDerivAt (quasi ω m) (2*π*ω) 0:=by
  have D:HasDerivAt (fun z:ℝ=>ω^2+(m*z)^2) 0 0:=by
    convert (((hasDerivAt_id' (0:ℝ)).const_mul m).pow 2).const_add (ω^2) using 1 <;>norm_num
  have M:HasDerivAt (mag ω m) 0 0:=by
    convert D.sqrt (by simp;positivity) using 1 <;>try simp [mag]
    rfl
  have S:HasDerivAt step 1 0:=by
    convert (hasDerivAt_id' (0:ℝ)).div (((hasDerivAt_id' (0:ℝ)).pow 2).const_sub 1) (by norm_num) using 1 <;>try norm_num [step]
    funext x;rfl
  convert (S.mul M).const_mul (2*π) using 1 <;>try simp [quasi,step,mag,Real.sqrt_sq_eq_abs,abs_of_pos W]
  funext x;unfold quasi step mag;ring
theorem plus_residue (ω m:ℝ):
    Tendsto (fun z:ℝ=>(z-1)*quasi ω m z) (𝓝[≠] 1) (𝓝 (-π*mag ω m 1)):=by
  let F:=fun z:ℝ=> -2*π*z*mag ω m z/(1+z)
  have C:ContinuousAt F 1:=by unfold F mag;fun_prop (disch := norm_num)
  have J:Tendsto F (𝓝[≠] 1) (𝓝 (-π*mag ω m 1)):=by
    convert C.tendsto.mono_left nhdsWithin_le_nhds using 1
    unfold F;ring
  apply J.congr'
  have E:∀ᶠ z:ℝ in 𝓝[≠] 1,z≠ -1:=eventually_nhdsWithin_of_eventually_nhds (eventually_ne_nhds (by norm_num))
  filter_upwards [self_mem_nhdsWithin,E] with z Z N
  have Z':z≠1:=Z
  have R:1-z^2≠0:=by
    rw [show 1-z^2=(1-z)*(1+z) by ring]
    exact mul_ne_zero (sub_ne_zero.mpr Z'.symm) (by intro H;apply N;linarith)
  unfold F quasi step;field_simp [R,Z',N,show 1+z≠0 by intro E;apply (show z≠ -1 from by assumption);linarith,show 1-z≠0 by intro E;apply (show z≠1 from by assumption);linarith] <;>ring
theorem minus_residue (ω m:ℝ):
    Tendsto (fun z:ℝ=>(z+1)*quasi ω m z) (𝓝[≠] (-1)) (𝓝 (-π*mag ω m (-1))) :=by
  let F:=fun z:ℝ=>2*π*z*mag ω m z/(1-z)
  have C:ContinuousAt F (-1):=by unfold F mag;fun_prop (disch := norm_num)
  have J:Tendsto F (𝓝[≠] (-1)) (𝓝 (-π*mag ω m (-1))):=by
    convert C.tendsto.mono_left nhdsWithin_le_nhds using 1
    unfold F;ring
  apply J.congr'
  have E:∀ᶠ z:ℝ in 𝓝[≠] (-1),z≠1:=eventually_nhdsWithin_of_eventually_nhds (eventually_ne_nhds (by norm_num))
  filter_upwards [self_mem_nhdsWithin,E] with z Z N
  have Z':z≠ -1:=Z
  have R:1-z^2≠0:=by
    rw [show 1-z^2=(1-z)*(1+z) by ring]
    exact mul_ne_zero (sub_ne_zero.mpr N.symm) (by intro H;apply Z';linarith)
  unfold F quasi step;field_simp [R,Z',N,show 1+z≠0 by intro E;apply (show z≠ -1 from by assumption);linarith,show 1-z≠0 by intro E;apply (show z≠1 from by assumption);linarith] <;>ring
theorem physical_charge_units (τ κ ω m t:ℝ) (P:0<τ) (K:0≤κ)
    (H:pullback κ ω m t 0 1 0 1 0+pullback κ ω m t 0 0 1 0 1=0):
    Jtotal τ ω m t/τ=ω ∧ Echarge τ κ t/τ=mag ω m 1 ∧ Echarge τ κ t/τ=mag ω m (-1):=by
  obtain ⟨E,A,B⟩:=integrated τ κ ω m t
  have J:Jtotal τ ω m t=τ*ω:=by unfold Jtotal;rw [A,B];ring
  have W:κ^2=ω^2+m^2:=(virasoro κ ω m t 0).2.mp H
  have R:mag ω m 1=κ:=by unfold mag;rw [mul_one,←W,Real.sqrt_sq K]
  have S:mag ω m (-1)=κ:=by unfold mag;rw [mul_neg,mul_one,neg_sq,←W,Real.sqrt_sq K]
  rw [E,J,R,S];refine ⟨?_,?_,?_⟩ <;> field_simp [P.ne']
end AdS5CFT4.Perturbative.CircularCurve
#print axioms AdS5CFT4.Perturbative.CircularCurve.independent_vector
#print axioms AdS5CFT4.Perturbative.CircularCurve.slope_zero
#print axioms AdS5CFT4.Perturbative.CircularCurve.plus_residue
#print axioms AdS5CFT4.Perturbative.CircularCurve.minus_residue
