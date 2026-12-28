import AdS5CFT4.Gauge.CylinderSphaleronAction
/-! Physical Chern–Simons and Pontryagin from the original
finite matrices in the oriented right-invariant frame. Use the
anti-Hermitian connection a=-iA corresponding to the earlier
Hermitian F=dA−iA∧A convention, dθ(E_j,E_k)=+2ε_jki/R.
No integer winding is inferred from the mechanical potential. -/
noncomputable section
namespace AdS5CFT4.Gauge.CylinderSphaleron
open Matrix Complex Real
open scoped Matrix
def aa(R f:ℝ)(i:Fin 3):M:=(-Complex.I) • X R f i
def daa(R f:ℝ)(j k:Fin 3):M:=
    ∑i:Fin 3,(((2/R)*eps j k i:ℝ):ℂ) • aa R f i
def antiE(R v:ℝ)(i:Fin 3):M:=(-Complex.I) • E R v i
def antiB(R f:ℝ)(i:Fin 3):M:=(-Complex.I) • B R f i
def csQuadratic(R f:ℝ):ℂ:=∑i:Fin 3,(aa R f i*daa R f (cyc1 i) (cyc2 i)).trace
def csCubic(R f:ℝ):ℂ:=∑i:Fin 3,∑j:Fin 3,∑k:Fin 3,
  (eps i j k:ℂ)*(aa R f i*aa R f j*aa R f k).trace
theorem aa_read(R f:ℝ)(i:Fin 3):aa R f i=(Complex.I*((f/R:ℝ):ℂ)) • J i:=by
  unfold aa X
  rw [smul_smul]
  push_cast
  congr 1
  ring
theorem daa_read(R f:ℝ)(i:Fin 3):
    daa R f (cyc1 i) (cyc2 i)=(Complex.I*((2*f/R^2:ℝ):ℂ)) • J i:=by
  have C (k:Fin 3):eps (cyc1 i) (cyc2 i) k=if i=k then 1 else 0:=by
    fin_cases i <;>fin_cases k <;>norm_num [cyc1,cyc2,eps]
  unfold daa
  simp_rw [C]
  rw [Finset.sum_eq_single i]
  · rw [if_pos rfl,aa_read,smul_smul]
    apply congrArg (fun z:ℂ=>z • J i)
    push_cast
    ring
  · intro k _ hk
    rw [if_neg (Ne.symm hk),mul_zero,Complex.ofReal_zero,zero_smul]
  · simp
theorem trace3(i j k:Fin 3):(J i*J j*J k).trace=2*Complex.I*(eps i j k:ℂ):=by
  rw [generator_product,add_mul,Matrix.trace_add,smul_mul_assoc,Matrix.trace_smul,Finset.sum_mul,Matrix.trace_sum]
  simp_rw [smul_mul_assoc,Matrix.trace_smul,gen_trace_pair]
  by_cases h:i=j
  · subst j
    simp [gen_trace]
    fin_cases i <;>fin_cases k <;>norm_num [Fin.sum_univ_three,eps]
  · simp [h,Finset.mul_sum,Finset.sum_ite_eq',Finset.mem_univ,smul_eq_mul]
    ring
theorem cs_quadratic_read(R f:ℝ)(hr:R≠0):
    csQuadratic R f=(-12*f^2/R^3:ℝ):=by
  unfold csQuadratic
  simp_rw [aa_read,daa_read,smul_mul_smul,gen_square,Matrix.trace_smul]
  norm_num [Fin.sum_univ_three,smul_eq_mul]
  push_cast
  ring_nf <;>simp [Complex.I_sq] <;>ring
theorem cs_cubic_read(R f:ℝ)(hr:R≠0):
    csCubic R f=(12*f^3/R^3:ℝ):=by
  unfold csCubic
  simp_rw [aa_read,smul_mul_smul,Matrix.trace_smul,trace3,smul_eq_mul]
  norm_num [Fin.sum_univ_three,eps,Complex.ofReal_div]
  push_cast
  ring_nf <;>simp [Complex.I_sq] <;>ring
def actualCS(R f:ℝ):ℝ:= -spatialVolume R/(8*π^2)*(csQuadratic R f+2*csCubic R f/3).re
def Ncs(f:ℝ):ℝ:=3*f^2-2*f^3
theorem cs_read(R f:ℝ)(hr:R≠0):actualCS R f=Ncs f:=by
  unfold actualCS spatialVolume Ncs
  rw [cs_quadratic_read R f hr,cs_cubic_read R f hr]
  norm_num [Complex.add_re,Complex.mul_re,Complex.div_re]
  simp only [←Complex.ofReal_pow,Complex.ofReal_re,Complex.ofReal_im]
  field_simp [hr,pi_ne_zero] <;>ring
def pontryaginRate(R f v:ℝ):ℝ:=
  -spatialVolume R/(8*π^2)*(2*∑i:Fin 3,(antiE R v i*antiB R f i).trace).re
theorem pontryagin_read(R f v:ℝ)(hr:R≠0):
    pontryaginRate R f v=6*v*f*(1-f):=by
  unfold pontryaginRate spatialVolume antiE antiB E X
  simp_rw [magnetic_read R f hr,smul_smul,smul_mul_smul,gen_square,Matrix.trace_smul]
  norm_num [Fin.sum_univ_three,smul_eq_mul,Complex.mul_re,Complex.mul_im]
  simp only [←Complex.ofReal_pow,Complex.ofReal_re,Complex.ofReal_im]
  have S:(2*(f:ℂ)*((f:ℂ)-1)/(↑(R^2):ℂ)).re=2*f*(f-1)/R^2:=by
    rw [←Complex.ofReal_one,←Complex.ofReal_sub,←Complex.ofReal_ofNat,←Complex.ofReal_mul,←Complex.ofReal_mul,←Complex.ofReal_div]
    rfl
  rw [S]
  field_simp [hr,pi_ne_zero] <;>ring
theorem actual_CS_jet {f:ℝ→ℝ}{v t:ℝ}(hf:HasDerivAt f v t){R:ℝ}(hr:R≠0):
    HasDerivAt (fun t=>actualCS R (f t)) (pontryaginRate R (f t) v) t:=by
  simp_rw [cs_read R _ hr,pontryagin_read R _ _ hr]
  apply (((hf.pow 2).const_mul 3).sub ((hf.pow 3).const_mul 2)).congr_deriv
  ring
theorem two_vacua_and_sphaleron(R:ℝ)(hr:R≠0):
    actualCS R 0=0∧actualCS R 1=1∧actualCS R (1/2)=1/2:=by
  norm_num [cs_read R _ hr,Ncs]
#print axioms cs_read
#print axioms actual_CS_jet
#print axioms two_vacua_and_sphaleron
end AdS5CFT4.Gauge.CylinderSphaleron
