import AdS5CFT4.SUSY.D3KSEWarpSolution
/-! Original zero-worldvolume-F D3 κ projection in the full
warped multi-center Cartesian background. Standard oriented
κ=−i Γ_induced(0123)/sqrt(−det g) is source input.
Parallel and the orthogonal 4-ND 0145 probe are literal
different static embeddings. No near-horizon replacement. -/
noncomputable section
namespace AdS5CFT4.SUSY.IIBSpin.WarpD3
open Matrix BigOperators Real
open AdS5CFT4.Moduli AdS5CFT4.Moduli.Warp
open AdS5CFT4.SUSY.D3WarpKSE
open Ix
def parIndex(i:Fin 4):Ix:=p i
def orthIndex(i:Fin 4):Ix:=![p 0,p 1,t 0,t 1] i
def pulledMetric(A:ℝ)(idx:Fin 4→Ix):Matrix (Fin 4) (Fin 4) ℝ:=
 fun i j=>Warp.metric A (idx i) (idx j)
def pulledGamma(A:ℝ)(idx:Fin 4→Ix)(i:Fin 4):M32:=
 (frameScale A (idx i):ℂ) • frameGamma (idx i)
def volume(A:ℝ)(idx:Fin 4→Ix):M32:=
 (pulledGamma A idx 0*pulledGamma A idx 1)*(pulledGamma A idx 2*pulledGamma A idx 3)
def kappa(A:ℝ)(idx:Fin 4→Ix):M32:=
 (-Complex.I/(sqrt (-(pulledMetric A idx).det):ℝ)) • volume A idx
lemma parMetric(A:ℝ):pulledMetric A parIndex=Matrix.diagonal (fun i=>exp (-2*A)*Warp.η i):=by
 ext i j;by_cases h:i=j <;>simp [pulledMetric,parIndex,Warp.metric,ηm,h,Matrix.diagonal_apply]
lemma orthMetric(A:ℝ):pulledMetric A orthIndex=Matrix.diagonal ![-exp (-2*A),exp (-2*A),exp (2*A),exp (2*A)]:=by
 ext i j
 fin_cases i <;>fin_cases j <;>simp [pulledMetric,orthIndex,Warp.metric,ηm,kd,Warp.η,Matrix.diagonal_apply]
lemma parDet(A:ℝ):(pulledMetric A parIndex).det= -(exp (-A))^8:=by
 rw [parMetric,Matrix.det_diagonal]
 norm_num [Fin.prod_univ_succ,Warp.η]
 rw [show -(2*A)= -A+-A by ring,Real.exp_add]
 ring
theorem parSqrt(A:ℝ):sqrt (-(pulledMetric A parIndex).det)=(exp (-A))^4:=by
 rw [parDet,neg_neg,show (exp (-A))^8=((exp (-A))^4)^2 by ring,Real.sqrt_sq (by positivity)]
theorem orthDet(A:ℝ):(pulledMetric A orthIndex).det= -1:=by
 rw [orthMetric,Matrix.det_diagonal]
 norm_num [Fin.prod_univ_succ]
 rw [show exp (-(2*A))*(exp (-(2*A))*(exp (2*A)*exp (2*A)))=(exp (-(2*A))*exp (2*A))^2 by ring,
  ←Real.exp_add,show -(2*A)+2*A=0 by ring,Real.exp_zero]
 norm_num
lemma orthSqrt(A:ℝ):sqrt (-(pulledMetric A orthIndex).det)=1:=by rw [orthDet,neg_neg,sqrt_one]
def orthWord:M32:=(P 0*P 1)*(N 0*N 1)
def orthGate:M32:=Complex.I • orthWord
lemma parVolume(A:ℝ):volume A parIndex=((exp (-A):ℂ)^4) • W:=by
 unfold volume pulledGamma parIndex frameScale frameGamma sg
 simp only [neg_one_mul,smul_mul_assoc,mul_smul_comm,smul_smul]
 congr 1
 ring
lemma orthVolume(A:ℝ):volume A orthIndex=orthWord:=by
 unfold volume pulledGamma orthIndex frameScale frameGamma sg orthWord
 simp [
 neg_one_mul,one_mul,smul_mul_assoc,mul_smul_comm,smul_smul]
 have H:Complex.exp (A:ℂ)*Complex.exp (-(A:ℂ))=1:=by rw [←Complex.exp_add,add_neg_cancel,Complex.exp_zero]
 rw [show Complex.exp (A:ℂ)*Complex.exp (A:ℂ)*(Complex.exp (-(A:ℂ))*Complex.exp (-(A:ℂ)))=
   (Complex.exp (A:ℂ)*Complex.exp (-(A:ℂ)))^2 by ring,H,one_pow,one_smul]
theorem actual_parallel_kappa(A:ℝ):kappa A parIndex= -gate:=by
 unfold kappa gate
 rw [parSqrt,parVolume,smul_smul,←neg_smul]
 have nz:(exp (-A):ℂ)≠0:=by exact_mod_cast (exp_pos (-A)).ne'
 congr 1
 push_cast
 field_simp [nz]
theorem actual_orth_kappa(A:ℝ):kappa A orthIndex= -orthGate:=by
 rw [kappa,orthSqrt,orthVolume,Complex.ofReal_one,div_one,orthGate,neg_smul]
#print axioms parDet
#print axioms orthDet
#print axioms actual_parallel_kappa
#print axioms actual_orth_kappa
end AdS5CFT4.SUSY.IIBSpin.WarpD3
