import AdS5CFT4.Perturbative.S4MirrorOneDynamic
import AdS5CFT4.Perturbative.S4MirrorPoleCertificate
/-! # Independent consistency check on the complete Q=1 bound state
The actual four upper dynamical simple-pole coefficients sum to a
nonzero rational i-residue readout. Combine this with the independent
central Laurent jet; compare with the previously verified whole real
integral. This verifies a finite example, not an all-Q contour theorem. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.S4Mirror
open Complex Filter Finset
open scoped BigOperators

theorem dynRes_nonzero(i:Fin 4):dynRes i≠0:=by
  let a:=dynMode i
  have A:a≠0:=by
    dsimp [a]
    have P:=hiLo_pos.1
    have L:=hiLo_pos.2
    fin_cases i <;>simp [dynMode] <;>linarith
  intro H
  change (((shiftC a:ℂ)*(2*I)+(shiftD (a^2):ℂ))/(4*I))=0 at H
  have E:((shiftC a:ℂ)*(2*I)+(shiftD (a^2):ℂ))=0:=by
    have J:((4:ℂ)*I)≠0:=mul_ne_zero (by norm_num) I_ne_zero
    simpa using (div_eq_iff J).mp H
  have B:=congrArg Complex.re E
  have C:=congrArg Complex.im E
  have D0:shiftD (a^2)=0:=by simpa [Complex.add_re,Complex.mul_re,Complex.mul_im] using B
  have C0:shiftC a=0:=by
    norm_num [Complex.add_im,Complex.mul_im,Complex.mul_re] at C
    linarith
  unfold shiftC at C0
  unfold shiftD at D0
  have P:a^2+4≠0:=by positivity
  have M:= (div_eq_iff (mul_ne_zero (mul_ne_zero (by norm_num: (4:ℝ)≠0) A) P)).mp C0
  have N:= (div_eq_iff (mul_ne_zero (by norm_num:(4:ℝ)≠0) P)).mp D0
  have U:coeffA (a^2)*(a^2+4)=0:=by linarith
  have V:coeffB (a^2)=0:=by linarith
  have W:coeffA (a^2)=0:=(mul_eq_zero.mp U).resolve_right P
  unfold coeffA at W
  unfold coeffB at V
  linarith

theorem dyn_readout_sum:I*(∑j:Fin 4,dynRes j)=52186975/5230760976:=by
  have S:((shiftD rootU:ℂ)+(shiftD rootV:ℂ))=52186975/2615380488:=by
    have E:=congrArg Complex.ofReal shiftD_sum
    push_cast at E
    exact E
  calc
    _=((shiftD rootU:ℂ)+(shiftD rootV:ℂ))/2:=by
      rw [Fin.sum_univ_four]
      simp [dynRes,dynMode,shiftC_neg,neg_sq,rootU_eq,rootV_eq]
      field_simp [I_ne_zero] <;>ring
    _=_:=by rw [S];norm_num

theorem dyn_readout_nonzero:(∑j:Fin 4,dynRes j)≠0:=by
  intro E
  have H:=dyn_readout_sum
  rw [E,mul_zero] at H
  norm_num at H

theorem central_Qone:a3 (1:ℂ)= -(52280/194481):=by
  have H:=physical_central_difference (q:=1) (by norm_num)
  norm_num [F,Fnum,Aminus] at H
  exact H

theorem exact_Qone_residue_check:
    (∫q:ℝ,rawKernel 1 q)/(2*(Real.pi:ℂ))=-a3 1+I*(∑j:Fin 4,dynRes j):=by
  rw [actual_Qone_integral,central_Qone,dyn_readout_sum]
  unfold oneMass
  push_cast
  have P:(Real.pi:ℂ)≠0:=by exact_mod_cast Real.pi_ne_zero
  field_simp [P] <;>norm_num

end AdS5CFT4.Perturbative.QSC.S4Mirror
#print axioms AdS5CFT4.Perturbative.QSC.S4Mirror.dyn_readout_sum
#print axioms AdS5CFT4.Perturbative.QSC.S4Mirror.exact_Qone_residue_check
