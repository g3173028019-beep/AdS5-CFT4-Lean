import AdS5CFT4.SUSY.SchurAdS5Gamma
import Mathlib.Analysis.Calculus.Deriv.Inv
/-! Actual Euclidean AdS5 Poincare coframe e^a=L/z dx^a, radial 0.
The spin connection is checked by the Cartan torsion equation,
antisymmetry and the actual coframe derivative. Contracting the genuine
Clifford matrices gives the −2 Γ^0/L term in the Dirac operator. -/
noncomputable section
namespace AdS5CFT4.SUSY.SchurKK
open Finset Matrix
def δ(i j:Fin 5):ℝ:=if i=j then 1 else 0
def frame(L z:ℝ)(a μ:Fin 5):ℝ:=L/z*δ a μ
def dframe(L z:ℝ)(ν a μ:Fin 5):ℝ:= -(L/z^2)*δ ν 0*δ a μ
def omega(z:ℝ)(μ a b:Fin 5):ℝ:=(δ a 0*δ μ b-δ b 0*δ μ a)/z
lemma delta_swap(i j:Fin 5):δ i j=δ j i:=by unfold δ;by_cases h:i=j <;>simp [h,eq_comm]
theorem actual_frame_derivative(L:ℝ){z:ℝ}(H:z≠0)(a μ:Fin 5):
 HasDerivAt (fun t=>frame L t a μ) (dframe L z 0 a μ) z:=by
 unfold frame dframe δ
 convert ((((hasDerivAt_id z).inv H).const_mul L).mul_const (if a=μ then 1 else 0)) using 1
 · funext t;change L/t*(if a=μ then 1 else 0)=L*t⁻¹*(if a=μ then 1 else 0);ring
 · field_simp [H] <;>simp <;>ring
theorem metric_compatible(z:ℝ)(μ a b:Fin 5):omega z μ a b+omega z μ b a=0:=by unfold omega;ring
lemma delta_contract(i j:Fin 5):(∑b:Fin 5,δ i b*δ b j)=δ i j:=by unfold δ;simp [mul_ite,ite_mul]
lemma omega_frame_contract(L z:ℝ)(ν a μ:Fin 5):
 (∑b:Fin 5,omega z ν a b*frame L z b μ)=L/z^2*(δ a 0*δ ν μ-δ ν a*δ μ 0):=by
 unfold omega frame
 have E(b:Fin 5):((δ a 0*δ ν b-δ b 0*δ ν a)/z)*(L/z*δ b μ)=
    L/z^2*(δ a 0*(δ ν b*δ b μ)-δ ν a*(δ 0 b*δ b μ)):=by
   rw [delta_swap b 0];ring
 simp_rw [E]
 rw [←mul_sum,sum_sub_distrib,←mul_sum,←mul_sum,delta_contract,delta_contract,delta_swap 0 μ]
theorem actual_torsion_zero(L z:ℝ)(a μ ν:Fin 5):
 dframe L z ν a μ-dframe L z μ a ν+
 (∑b:Fin 5,(omega z ν a b*frame L z b μ-omega z μ a b*frame L z b ν))=0:=by
 rw [sum_sub_distrib,omega_frame_contract,omega_frame_contract]
 unfold dframe
 rw [delta_swap ν μ,delta_swap ν a,delta_swap μ a];ring
def spinConn(z:ℝ)(μ:Fin 5):Mat:=
 (1/4:ℂ) • (∑a:Fin 5,∑b:Fin 5,(omega z μ a b:ℂ) • (Γ a*Γ b))
theorem actual_spinConn(z:ℝ)(μ:Fin 5):
 spinConn z μ=(1/(4*(z:ℂ))) • (Γ 0*Γ μ-Γ μ*Γ 0):=by
 fin_cases μ <;>simp [spinConn,omega,δ,Fin.sum_univ_succ,smul_sub,smul_smul] <;>module
lemma each_contract {z:ℝ}(μ:Fin 5):
 Γ μ*spinConn z μ=(if μ=0 then 0 else (-1/(2*(z:ℂ))) • Γ 0):=by
 rw [actual_spinConn]
 by_cases h:μ=0
 · subst μ;simp
 · rw [if_neg h,Matrix.mul_smul,mul_sub,←mul_assoc,←mul_assoc,gamma_anti h,neg_mul,mul_assoc,gamma_square,mul_one,one_mul]
   module
theorem actual_dirac_connection(L z:ℝ)(Z:z≠0):
 (∑μ:Fin 5,((z:ℂ)/(L:ℂ)) • (Γ μ*spinConn z μ))=(-2/(L:ℂ)) • Γ 0:=by
 have D:(z:ℂ)≠0:=Complex.ofReal_ne_zero.mpr Z
 have E:((z:ℂ)/(L:ℂ))*(-1/(2*(z:ℂ)))= -1/(2*(L:ℂ)):=by
   by_cases H:(L:ℂ)=0
   · simp [H]
   · field_simp [D,H] <;>ring
 have R(μ:Fin 5):((z:ℂ)/(L:ℂ)) • (Γ μ*spinConn z μ)=if μ=0 then 0 else (-1/(2*(L:ℂ))) • Γ 0:=by
   rw [each_contract];by_cases H:μ=0 <;>simp [H,smul_smul,E]
 simp_rw [R]
 let M:Mat:=(-1/(2*(L:ℂ))) • Γ 0
 change (∑μ:Fin 5,if μ=0 then 0 else M)=_
 have Q(μ:Fin 5):(if μ=0 then (0:Mat) else M)=M-(if μ=0 then M else 0):=by split_ifs <;>simp
 simp_rw [Q]
 rw [sum_sub_distrib,sum_ite_eq']
 simp only [sum_const,card_univ,Fintype.card_fin,mem_univ,ite_true]
 calc (5:ℕ) • M-M=((5:ℂ)-1) • M:=by
        rw [←Nat.cast_smul_eq_nsmul ℂ,sub_smul,one_smul]
        rfl
      _=_:=by dsimp [M];rw [smul_smul];congr 1;ring
#print axioms actual_torsion_zero
#print axioms actual_spinConn
#print axioms actual_dirac_connection
end AdS5CFT4.SUSY.SchurKK
