import AdS5CFT4.SUSY.D3KSEProbeGeometry
/-! Selected static oriented flavour D7 probe (external
N=2 flavour extension, not a new pure N=4 spectrum).
Physical zero-worldvolume-F D7 κ=−i Γ_induced(01234567)/
sqrt(−det g), in the same doublet/orientation convention
as the previous D3 source. Worldvolume spans all four
world axes plus four transverse coordinate axes, with
the last two transverse coordinates fixed. The actual
full warped D3 metric and gamma prescription are used.
No backreaction or thermal embedding.
-/
noncomputable section
namespace AdS5CFT4.SUSY.IIBSpin.WarpD3
open Matrix BigOperators Real
open AdS5CFT4.Moduli AdS5CFT4.Moduli.Warp
open AdS5CFT4.SUSY.D3WarpKSE Ix
abbrev D7Ix:=Fin 4⊕Fin 4
def transIndex(i:Fin 4):Ix:=t (Fin.castLE (by decide:4≤6) i)
def d7Index:D7Ix→Ix:=Sum.elim p transIndex
def d7Metric(A:ℝ):Matrix D7Ix D7Ix ℝ:=fun i j=>Warp.metric A (d7Index i) (d7Index j)
lemma actual_d7metric(A:ℝ):
 d7Metric A=Matrix.diagonal (fun i:D7Ix=>Sum.elim (fun a=>exp (-2*A)*Warp.η a) (fun _=>exp (2*A)) i):=by
 ext i j
 rcases i with i|i <;>rcases j with j|j <;>by_cases h:i=j <;>
 simp [d7Metric,d7Index,transIndex,Warp.metric,ηm,kd,h,Matrix.diagonal_apply]
theorem actual_d7det(A:ℝ):(d7Metric A).det= -1:=by
 rw [actual_d7metric,Matrix.det_diagonal,Fintype.prod_sum_type]
 norm_num [Fin.prod_univ_succ,Warp.η]
 have E:exp (-(2*A))*exp (2*A)=1:=by rw [←Real.exp_add,show -(2*A)+2*A=0 by ring,Real.exp_zero]
 calc
  _= (exp (-(2*A))*exp (2*A))^4:=by ring
  _= 1:=by rw [E];norm_num
lemma actual_d7sqrt(A:ℝ):sqrt (-(d7Metric A).det)=1:=by rw [actual_d7det,neg_neg,sqrt_one]
def nFour:M32:=(N 0*N 1)*(N 2*N 3)
lemma transGamma(A:ℝ)(i:Fin 4):pulledGamma A transIndex i=(exp A:ℂ) • N (Fin.castLE (by decide:4≤6) i):=by simp only [pulledGamma,transIndex,frameScale,frameGamma,sg,one_mul]
lemma transVolume(A:ℝ):volume A transIndex=((exp A:ℂ)^4) • nFour:=by
 unfold volume
 rw [transGamma,transGamma,transGamma,transGamma]
 change (((exp A:ℂ) • N 0)*((exp A:ℂ) • N 1))*(((exp A:ℂ) • N 2)*((exp A:ℂ) • N 3))=_
 simp only [smul_mul_assoc,mul_smul_comm,smul_smul]
 rw [show (exp A:ℂ)*exp A*(exp A*exp A)=(exp A:ℂ)^4 by ring]
 rfl
def d7Volume(A:ℝ):M32:=volume A parIndex*volume A transIndex
theorem actual_d7volume(A:ℝ):d7Volume A=W*nFour:=by
 unfold d7Volume
 rw [parVolume,transVolume,smul_mul_assoc,mul_smul_comm,smul_smul]
 have H:(exp (-A):ℂ)*(exp A:ℂ)=1:=by
  rw [←Complex.ofReal_mul,←Real.exp_add,neg_add_cancel,Real.exp_zero,Complex.ofReal_one]
 rw [←mul_pow,H,one_pow,one_smul]
def d7Kappa(A:ℝ):M32:=(-Complex.I/(sqrt (-(d7Metric A).det):ℝ)) • d7Volume A
theorem actual_d7kappa(A:ℝ):d7Kappa A= -(gate*nFour):=by
 unfold d7Kappa gate
 rw [actual_d7sqrt,actual_d7volume,Complex.ofReal_one,div_one,smul_mul_assoc,neg_smul]
#print axioms actual_d7metric
#print axioms actual_d7det
#print axioms actual_d7volume
#print axioms actual_d7kappa
end AdS5CFT4.SUSY.IIBSpin.WarpD3
