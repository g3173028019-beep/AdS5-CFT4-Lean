import AdS5CFT4.SUSY.HooftLineSphereChart
import AdS5CFT4.SUSY.MonopoleFermionGram
import AdS5CFT4.SUSY.CylinderQuaternionSpin
/-! The true local magnetic-line gaugino projector for the chosen
Cartan singularity, using the already calibrated 10d MW Clifford
matrices. The radial unit vector is the actual chart on S², not a
fixed artificial spin direction. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.IIBSpin.HooftLine
open Dyon
open AdS5CFT4.SUSY.HooftLine (n dot3 radius_dot)
def Nslash(u φ:ℝ):M32:=∑i:Fin 3,(n u φ i:ℂ) • spatialΓ i
abbrev P:=magneticP
lemma spatial_eq(i:Fin 3):spatialΓ i=Cylinder.sp i:=by fin_cases i <;>rfl
lemma vol_eq:vol3=Cylinder.vol:=rfl
lemma sp_vol_comm(i:Fin 3):vol3*spatialΓ i=spatialΓ i*vol3:=by
 rw [spatial_eq,vol_eq,Cylinder.vol_comm]
lemma sp_anti(i j:Fin 3)(h:i≠j):spatialΓ i*spatialΓ j= -(spatialΓ j*spatialΓ i):=by
 rw [spatial_eq,spatial_eq,Cylinder.sp_anti i j h]
lemma sp_sq(i:Fin 3):spatialΓ i*spatialΓ i=1:=by rw [spatial_eq,Cylinder.sp_sq]
lemma N_sq{u:ℝ}(hu:0<u)(hv:u<1)(φ:ℝ):Nslash u φ*Nslash u φ=1:=by
 unfold Nslash
 simp only [Fin.sum_univ_three,add_mul,mul_add,smul_mul_smul,sp_sq,
  sp_anti 1 0 (by decide),sp_anti 2 0 (by decide),sp_anti 2 1 (by decide),smul_neg]
 calc
  _=(((n u φ 0:ℂ)^2+(n u φ 1:ℂ)^2+(n u φ 2:ℂ)^2)) • (1:M32):=by module
  _=1:=by
   have E:=congrArg Complex.ofReal (radius_dot hu hv φ)
   simp only [dot3,Fin.sum_univ_three,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_one] at E
   rw [show (n u φ 0:ℂ)^2+(n u φ 1:ℂ)^2+(n u φ 2:ℂ)^2=1 by simpa [pow_two] using E,one_smul]
lemma P_sp_anti(i:Fin 3):P*spatialΓ i= -(spatialΓ i*P):=by
 change H*vol3*spatialΓ i=_
 rw [mul_assoc,sp_vol_comm,←mul_assoc,spatial_anti_h,neg_mul,mul_assoc];rfl
lemma P_T_comm:P*T=T*P:=by
 change H*vol3*T=T*(H*vol3)
 rw [mul_assoc,vol3_swap 0 (by decide) (by decide) (by decide),mul_neg,←mul_assoc,dg_anti 4 0 (by decide),neg_mul,neg_neg,mul_assoc]
lemma P_N_anti(u φ:ℝ):P*Nslash u φ= -(Nslash u φ*P):=by
 simp [Nslash,Matrix.mul_sum,Matrix.sum_mul,mul_smul_comm,smul_mul_assoc,P_sp_anti,smul_neg,Finset.sum_neg_distrib]
lemma H_N_anti(u φ:ℝ):H*Nslash u φ= -(Nslash u φ*H):=by
 simp [Nslash,Matrix.mul_sum,Matrix.sum_mul,mul_smul_comm,smul_mul_assoc,spatial_anti_h,smul_neg,Finset.sum_neg_distrib]
lemma N_H_N{u:ℝ}(hu:0<u)(hv:u<1)(φ:ℝ):
 Nslash u φ*H*Nslash u φ= -H:=by
 rw [mul_assoc,H_N_anti,mul_neg,←mul_assoc,N_sq hu hv,one_mul]
def magneticSpin(u φ:ℝ):M32:=
 ∑i:Fin 3,(n u φ i:ℂ) • (cycΓ i-spatialΓ i*H)
theorem actual_magnetic_factor(u φ:ℝ):magneticSpin u φ= -(Nslash u φ*H*(1-P)):=by
 have E:∀i:Fin 3,cycΓ i-spatialΓ i*H= -((spatialΓ i*H)*(1-P)):=by
  intro i
  have G:=variation_factor 0 1 i
  simp [reducedSpin,dyonP] at G
  rw [←G]
  abel
 simp_rw [magneticSpin,E,smul_neg,Finset.sum_neg_distrib,Nslash,Finset.sum_mul,smul_mul_assoc]
#print axioms N_sq
#print axioms P_N_anti
#print axioms N_H_N
#print axioms actual_magnetic_factor
end AdS5CFT4.SUSY.IIBSpin.HooftLine
