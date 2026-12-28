import AdS5CFT4.SUSY.AdSDiracKernelJets
/-! Actual massive Euclidean AdS5 Dirac bulk-to-boundary solution.
The measured ∂μ and original coframe spin connection are used. The
negative radial chirality on the source gives Δ=2+mL (m>0 standard
branch). The slash numerator changes the radial chirality in the
separated boundary response. -/
noncomputable section
namespace AdS5CFT4.SUSY.SchurKK
open Matrix Finset Real
set_option backward.isDefEq.respectTransparency false
lemma real_smul_mat(c:ℝ)(M:Mat):c • M=(c:ℂ) • M:=rfl
theorem slope_slash(a:ℝ)(X:EC):
 eslash (factorSlope a X)=
 ((a/(X 0)*kernelFactor a X:ℝ):ℂ) • Γ 0-
 (((2*a+1)*kernelFactor a X/radiusSq X:ℝ):ℂ) • eslash X:=by
 let A:ℂ:=(a/X 0*kernelFactor a X:ℝ)
 let B:ℂ:=((2*a+1)*kernelFactor a X/radiusSq X:ℝ)
 have H(i:Fin 5):(factorSlope a X i:ℂ)=(δ i 0:ℂ)*A-(X i:ℂ)*B:=by
  unfold factorSlope A B
  push_cast
  ring
 unfold eslash
 simp_rw [H,sub_smul]
 rw [sum_sub_distrib]
 have E(i:Fin 5):((δ i 0:ℂ)*A) • Γ i=if i=0 then A • Γ 0 else 0:=by
  by_cases h:i=0 <;>simp [δ,h]
 simp_rw [E]
 rw [sum_ite_eq']
 simp only [mem_univ,if_true]
 congr 1
 rw [Finset.smul_sum]
 apply Finset.sum_congr rfl;intro i _
 rw [smul_smul,mul_comm]
theorem slope_contract(a:ℝ)(X:EC)(h:0<X 0):
 (∑i:Fin 5,Γ i*kernelSlope a X i)=
 ((a/(X 0)*kernelFactor a X:ℝ):ℂ) • (Γ 0*diracNumerator X)+
 (((4-2*a)*kernelFactor a X:ℝ):ℂ) • sourceProj:=by
 have F:
   (∑i:Fin 5,Γ i*kernelSlope a X i)=eslash (factorSlope a X)*diracNumerator X+
    ((5*kernelFactor a X:ℝ):ℂ) • sourceProj:=by
  unfold kernelSlope eslash
  simp_rw [real_smul_mat,mul_add,Matrix.mul_smul]
  rw [sum_add_distrib,sum_mul]
  have G(i:Fin 5):Γ i*(Γ i*sourceProj)=sourceProj:=by rw [←mul_assoc,gamma_square,one_mul]
  simp_rw [G,Matrix.smul_mul]
  simp [sum_const,smul_smul,←Nat.cast_smul_eq_nsmul ℂ]
  apply Matrix.ext;intro i j
  simp [Matrix.smul_apply,smul_eq_mul,mul_assoc]
 rw [F,slope_slash,sub_mul,Matrix.smul_mul,Matrix.smul_mul,diracNumerator,slash_source_square]
 rw [smul_smul]
 have R:(radiusSq X:ℂ)≠0:=by exact_mod_cast (radiusSq_pos X h).ne'
 apply Matrix.ext;intro i j
 simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
 push_cast
 field_simp [R]
 ring
def scaledDirac(μ:ℝ)(X:EC)(V:Mat)(D:Fin 5→Mat):Mat:=
 (X 0:ℂ) • (∑i:Fin 5,Γ i*D i)-(2:ℂ) • (Γ 0*V)-(μ:ℂ) • V
theorem scaled_kernel(a μ:ℝ)(X:EC)(h:0<X 0):
 scaledDirac μ X (diracKernel a X) (kernelSlope a X)=
 ((a-2-μ:ℝ):ℂ) • diracKernel a X:=by
 unfold scaledDirac
 rw [slope_contract a X h,diracKernel,real_smul_mat,Matrix.mul_smul]
 simp only [smul_add,smul_smul]
 unfold diracNumerator
 rw [slash_source_radial]
 have R:(X 0:ℂ)≠0:=by exact_mod_cast h.ne'
 apply Matrix.ext;intro i j
 simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
 push_cast
 field_simp [R]
 ring
def originalDirac(L m:ℝ)(X:EC)(V:Mat)(D:Fin 5→Mat):Mat:=
 ((X 0:ℂ)/(L:ℂ)) • (∑i:Fin 5,Γ i*D i)+
 (∑i:Fin 5,((X 0:ℂ)/(L:ℂ)) • (Γ i*spinConn (X 0) i))*V-
 (m:ℂ) • V
theorem original_scaled{L:ℝ}(hL:0<L)(m:ℝ)(X:EC)(h:0<X 0)(V:Mat)(D:Fin 5→Mat):
 (L:ℂ) • originalDirac L m X V D=scaledDirac (m*L) X V D:=by
 unfold originalDirac scaledDirac
 rw [actual_dirac_connection L (X 0) h.ne',Matrix.smul_mul]
 have R:(L:ℂ)≠0:=by exact_mod_cast hL.ne'
 apply Matrix.ext;intro i j
 simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
 push_cast
 field_simp [R]
 ring
theorem actual_dirac_solution{L:ℝ}(hL:0<L)(m:ℝ)(X:EC)(h:0<X 0):
 originalDirac L m X (diracKernel (2+m*L) X)
   (fun i j k=>deriv (fun t:ℝ=>diracKernel (2+m*L) (shiftCoord X i t) j k) 0)=0:=by
 have E:(fun i j k=>deriv (fun t:ℝ=>diracKernel (2+m*L) (shiftCoord X i t) j k) 0)=
  kernelSlope (2+m*L) X:=funext (fun i=>Matrix.ext (fun j k=>(actual_kernel_deriv (2+m*L) X h i j k).deriv))
 rw [E]
 have H:=original_scaled hL m X h (diracKernel (2+m*L) X) (kernelSlope (2+m*L) X)
 rw [scaled_kernel (2+m*L) (m*L) X h] at H
 have Z:(2+m*L-2-m*L:ℝ)=0:=by ring
 rw [Z,Complex.ofReal_zero,zero_smul] at H
 exact (smul_eq_zero.mp H).resolve_left (by exact_mod_cast hL.ne')
#print axioms slope_slash
#print axioms slope_contract
#print axioms scaled_kernel
#print axioms original_scaled
#print axioms actual_dirac_solution
end AdS5CFT4.SUSY.SchurKK
