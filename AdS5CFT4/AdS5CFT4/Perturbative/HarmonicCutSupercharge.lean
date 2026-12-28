import AdS5CFT4.SUSY.Ward
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
/-! # Restored actual MHV cut factor on the two incoming spinors.
The massless four-point tree Parke--Taylor amplitude and two-body angular
phase-space normalization are explicit physical inputs. The numerator is
the existing true eight-component supercharge exterior product; the
per-flavor pair factor and actual Berezin contraction are derived. -/
noncomputable section
namespace AdS5CFT4.Perturbative.HarmonicCut.MHV
open AdS5CFT4.SUSY AdS5CFT4.SUSY.Ward Complex
open scoped BigOperators
set_option backward.isDefEq.respectTransparency false
abbrev V:=LegVector 4
abbrev A:=SuperPoly 4
def η (i a:Fin 4):V:=fun k=>if k=(i,a) then 1 else 0
def lead (θ:ℝ) (a:Fin 4):V:=η 0 a+(Real.sin θ:ℂ) • η 2 a-(Real.cos θ:ℂ) • η 3 a
def tail (θ:ℝ) (a:Fin 4):V:=η 1 a+(Real.cos θ:ℂ) • η 2 a+(Real.sin θ:ℂ) • η 3 a
def four (u v:Weyl) (θ:ℝ):Fin 4→Weyl:=
  ![u,v,(Real.sin θ:ℂ) • u+(Real.cos θ:ℂ) • v,-(Real.cos θ:ℂ) • u+(Real.sin θ:ℂ) • v]
def bracket (u v:Weyl):ℂ:=u 0*v 1-u 1*v 0
theorem actual_q (u v:Weyl) (θ:ℝ) (α:Fin 2) (a:Fin 4):
    qVector (four u v θ) α a=u α • lead θ a+v α • tail θ a:=by
  funext k;rcases k with ⟨i,b⟩
  fin_cases i <;>by_cases B:b=a <;>simp [qVector,four,lead,tail,η,B] <;>ring
theorem pair_wedge (u v:Weyl) (x y:V):
    ExteriorAlgebra.ι ℂ (u 0 • x+v 0 • y)*ExteriorAlgebra.ι ℂ (u 1 • x+v 1 • y)=
      bracket (fun α=>![u 0,u 1] α) (fun α=>![v 0,v 1] α) • (ExteriorAlgebra.ι ℂ x*ExteriorAlgebra.ι ℂ y):=by
  have S:ExteriorAlgebra.ι ℂ y*ExteriorAlgebra.ι ℂ x= -(ExteriorAlgebra.ι ℂ x*ExteriorAlgebra.ι ℂ y):=
    eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap ..)
  simp only [map_add,map_smul,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,smul_smul,ExteriorAlgebra.ι_sq_zero,smul_zero,
    S,smul_neg,zero_add,add_zero,bracket,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.head_cons]
  module
def pairDelta (u:Fin 4→Weyl) (a:Fin 4):A:=
  ExteriorAlgebra.ι ℂ (qVector u 0 a)*ExteriorAlgebra.ι ℂ (qVector u 1 a)
theorem pair_reduction (u v:Weyl) (θ:ℝ) (a:Fin 4):
    pairDelta (four u v θ) a=bracket (fun α=>![u 0,u 1] α) (fun α=>![v 0,v 1] α) •
      (ExteriorAlgebra.ι ℂ (lead θ a)*ExteriorAlgebra.ι ℂ (tail θ a)):=by
  rw [pairDelta,actual_q,actual_q,pair_wedge]
def parkTaylor (u:Fin 4→Weyl):ℂ:=bracket (u 0) (u 1)*bracket (u 1) (u 2)*bracket (u 2) (u 3)*bracket (u 3) (u 0)
theorem tree_denominator (u v:Weyl) (θ:ℝ):
    parkTaylor (four u v θ)=bracket u v^4*(Real.sin θ:ℂ)^2:=by
  have D:(Real.sin θ:ℂ)^2+(Real.cos θ:ℂ)^2=1:=by exact_mod_cast Real.sin_sq_add_cos_sq θ
  have K:bracket ((Real.sin θ:ℂ) • u+(Real.cos θ:ℂ) • v) (-(Real.cos θ:ℂ) • u+(Real.sin θ:ℂ) • v)=bracket u v:=by
    simp [bracket];simp only [←Complex.ofReal_cos,←Complex.ofReal_sin];linear_combination (u 0*v 1-u 1*v 0)*D
  change bracket u v*bracket v ((Real.sin θ:ℂ) • u+(Real.cos θ:ℂ) • v)*
    bracket ((Real.sin θ:ℂ) • u+(Real.cos θ:ℂ) • v) (-(Real.cos θ:ℂ) • u+(Real.sin θ:ℂ) • v)*
    bracket (-(Real.cos θ:ℂ) • u+(Real.sin θ:ℂ) • v) u=_
  rw [K];simp [bracket];simp only [←Complex.ofReal_cos,←Complex.ofReal_sin];ring
theorem angular_measure (u v:Weyl) (θ:ℝ) (U:bracket u v≠0) (S:Real.sin θ≠0):
    (bracket u v)^4/parkTaylor (four u v θ)*(2*Real.sin θ*Real.cos θ)=
      (2*(Real.cos θ/Real.sin θ):ℝ):=by
  rw [tree_denominator]
  have Sc:(Real.sin θ:ℂ)≠0:=by exact_mod_cast S
  push_cast;field_simp [U,Sc] <;>ring
def contract (i a:Fin 4):A→ₗ[ℂ]A:=CliffordAlgebra.contractLeft
  (LinearMap.proj (R:=ℂ) (φ:=fun _ :Fin 4×Fin 4=>ℂ) (i,a))
def read (a:Fin 4) (P:A):A:=contract 1 a (contract 0 a P)
def out1 (θ:ℝ) (a:Fin 4):V:=-(Real.sin θ:ℂ) • η 2 a+(Real.cos θ:ℂ) • η 3 a
def out2 (θ:ℝ) (a:Fin 4):V:=-(Real.cos θ:ℂ) • η 2 a-(Real.sin θ:ℂ) • η 3 a
def kernel (θ:ℝ) (a:Fin 4):A:=ExteriorAlgebra.ι ℂ (lead θ a)*ExteriorAlgebra.ι ℂ (tail θ a)
theorem shift_first (θ:ℝ) (a:Fin 4):
    lead θ a=η 0 a-out1 θ a:=by unfold lead out1;module
theorem shift_second (θ:ℝ) (a:Fin 4):
    tail θ a=η 1 a-out2 θ a:=by unfold tail out2;module
theorem cov_η (i j a:Fin 4):
    (LinearMap.proj (R:=ℂ) (φ:=fun _ :Fin 4×Fin 4=>ℂ) (i,a)) (η j a)=if i=j then 1 else 0:=by
  simp [η]
theorem kernel_read (θ:ℝ) (a:Fin 4) (w:A) (F:contract 0 a w=0) (G:contract 1 a w=0):
    read a (kernel θ a*w)=w:=by
  have L0:(LinearMap.proj (R:=ℂ) (φ:=fun _ :Fin 4×Fin 4=>ℂ) (0,a)) (lead θ a)=1:=by simp [lead,η]
  have L1:(LinearMap.proj (R:=ℂ) (φ:=fun _ :Fin 4×Fin 4=>ℂ) (0,a)) (tail θ a)=0:=by simp [tail,η]
  have T1:(LinearMap.proj (R:=ℂ) (φ:=fun _ :Fin 4×Fin 4=>ℂ) (1,a)) (tail θ a)=1:=by simp [tail,η]
  unfold read kernel contract at *
  rw [mul_assoc];simp only [CliffordAlgebra.contractLeft_ι_mul,L0,L1,T1,F,G,one_smul,zero_smul,mul_zero,sub_zero]
theorem cut_vac (θ:ℝ) (a:Fin 4):read a (kernel θ a)=1:=by
  simpa using kernel_read θ a 1 (by simp [contract]) (by simp [contract])
theorem cut_first (θ:ℝ) (a:Fin 4):
    read a (kernel θ a*ExteriorAlgebra.ι ℂ (η 0 a))=ExteriorAlgebra.ι ℂ (out1 θ a):=by
  have C:kernel θ a*ExteriorAlgebra.ι ℂ (lead θ a)=0:=by
    unfold kernel;rw [mul_assoc,show ExteriorAlgebra.ι ℂ (tail θ a)*ExteriorAlgebra.ι ℂ (lead θ a)=
      -(ExteriorAlgebra.ι ℂ (lead θ a)*ExteriorAlgebra.ι ℂ (tail θ a)) from eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap ..),
      mul_neg,←mul_assoc,ExteriorAlgebra.ι_sq_zero,zero_mul,neg_zero]
  rw [shift_first,map_sub,mul_sub,sub_eq_zero] at C
  rw [C]
  apply kernel_read <;>unfold contract <;>rw [CliffordAlgebra.contractLeft_ι] <;>simp [out1,η]
theorem cut_second (θ:ℝ) (a:Fin 4):
    read a (kernel θ a*ExteriorAlgebra.ι ℂ (η 1 a))=ExteriorAlgebra.ι ℂ (out2 θ a):=by
  have C:kernel θ a*ExteriorAlgebra.ι ℂ (tail θ a)=0:=by unfold kernel;rw [mul_assoc,ExteriorAlgebra.ι_sq_zero,mul_zero]
  rw [shift_second,map_sub,mul_sub,sub_eq_zero] at C
  rw [C]
  apply kernel_read <;>unfold contract <;>rw [CliffordAlgebra.contractLeft_ι] <;>simp [out2,η]
theorem complete_delta (u:Fin 4→Weyl):
    delta8 u=pairDelta u 0*pairDelta u 1*pairDelta u 2*pairDelta u 3:=by
  rw [delta8,ExteriorAlgebra.ιMulti_apply]
  have a0:order.symm (0:Fin 8)=(0,0):=rfl
  have a1:order.symm (1:Fin 8)=(0,1):=rfl
  have a2:order.symm (2:Fin 8)=(1,0):=rfl
  have a3:order.symm (3:Fin 8)=(1,1):=rfl
  have a4:order.symm (4:Fin 8)=(2,0):=rfl
  have a5:order.symm (5:Fin 8)=(2,1):=rfl
  have a6:order.symm (6:Fin 8)=(3,0):=rfl
  have a7:order.symm (7:Fin 8)=(3,1):=rfl
  simp [List.ofFn_succ,qFactors,pairDelta,a0,a1,a2,a3,a4,a5,a6,a7,mul_assoc]
theorem actual_supernumerator (u v:Weyl) (θ:ℝ):
    delta8 (four u v θ)=bracket u v^4 • (kernel θ 0*kernel θ 1*kernel θ 2*kernel θ 3):=by
  rw [complete_delta]
  simp only [pair_reduction,kernel,bracket,Matrix.cons_val_zero,Matrix.cons_val_one,smul_mul_assoc,mul_smul_comm,smul_smul]
  congr 1;ring
end AdS5CFT4.Perturbative.HarmonicCut.MHV
#print axioms AdS5CFT4.Perturbative.HarmonicCut.MHV.pair_reduction
#print axioms AdS5CFT4.Perturbative.HarmonicCut.MHV.angular_measure
#print axioms AdS5CFT4.Perturbative.HarmonicCut.MHV.cut_first
#print axioms AdS5CFT4.Perturbative.HarmonicCut.MHV.actual_supernumerator
