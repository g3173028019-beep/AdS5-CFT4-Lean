import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic
/-! SO(5)-invariant real 20′ direction of the actual SL(6)/SO(6)
potential (hep-th/0003103 Eqs.8–9, L=1). Generic matrix expansion
was previously checked in Protected.GaugedScalarPotential. Here
the specific diagonal canonical trajectory and ordinary derivatives
are measured, to fix the finite-temperature cubic contact sign. -/
noncomputable section
namespace AdS5CFT4.Gauge.ThermalCubic
open Real Matrix
def c(i:Fin 6):ℝ:=if i=0 then -5/sqrt 15 else 1/sqrt 15
def eig(φ:ℝ)(i:Fin 6):ℝ:=exp (c i*φ)
def T(φ:ℝ):Matrix (Fin 6) (Fin 6) ℝ:=diagonal (eig φ)
def Td(φ v:ℝ):Matrix (Fin 6) (Fin 6) ℝ:=diagonal (fun i=>c i*v*eig φ i)
def Ti(φ:ℝ):Matrix (Fin 6) (Fin 6) ℝ:=diagonal (fun i=>(eig φ i)⁻¹)
def potential(φ:ℝ):ℝ:=(T φ*T φ).trace-(T φ).trace^2/2
def canonicalV(φ:ℝ):ℝ:= -15/2*exp (2*φ/sqrt 15)-5*exp (-4*φ/sqrt 15)+exp (-10*φ/sqrt 15)/2
theorem color_sums : (∑i:Fin 6,c i)=0 ∧ (∑i:Fin 6,(c i)^2)=2:=by
  have S:sqrt (15:ℝ)^2=15:=sq_sqrt (by norm_num)
  simp [c,Fin.sum_univ_succ]
  constructor <;>field_simp [(sqrt_pos.mpr (by norm_num:0<(15:ℝ))).ne'] <;>nlinarith
theorem nondegenerate(φ:ℝ)(i:Fin 6):0<eig φ i:=exp_pos _
theorem determinant_one(φ:ℝ):(T φ).det=1:=by
  unfold T;rw [det_diagonal]
  simp_rw [eig,←exp_sum]
  rw [←Finset.sum_mul,color_sums.1,zero_mul,exp_zero]
theorem actual_inverse(φ:ℝ):Ti φ*T φ=1:=by
  unfold Ti T
  rw [diagonal_mul_diagonal]
  ext i j
  by_cases h:i=j
  · subst j;simp [(nondegenerate φ i).ne']
  · simp [h]
theorem actual_eigentangent(φ v:ℝ)(i:Fin 6):
    HasDerivAt (fun s=>eig (φ+s*v) i) (c i*v*eig φ i) 0:=by
  have D:=((hasDerivAt_const (0:ℝ) φ).add ((hasDerivAt_id (0:ℝ)).mul_const v)).const_mul (c i)
  have J:=D.exp
  apply J.congr_deriv
  simp [eig,Pi.add_apply] <;>ring
theorem actual_canonical_kinetic(φ v:ℝ):
    ((Ti φ*Td φ v)*(Ti φ*Td φ v)).trace/4=v^2/2:=by
  unfold Ti Td
  simp only [diagonal_mul_diagonal]
  have F(i:Fin 6):(eig φ i)⁻¹*(c i*v*eig φ i)=c i*v:=by
    field_simp [(nondegenerate φ i).ne']
  simp_rw [F]
  rw [trace_diagonal]
  simp_rw [show ∀i:Fin 6,c i*v*(c i*v)=v^2*(c i)^2 by intro i;ring]
  rw [←Finset.mul_sum,color_sums.2]
  ring
theorem actual_potential(φ:ℝ):potential φ=canonicalV φ:=by
  unfold potential T
  rw [diagonal_mul_diagonal,trace_diagonal,trace_diagonal]
  simp [eig,c,Fin.sum_univ_succ]
  have E:exp (-5/sqrt 15*φ)=exp (-5*φ/sqrt 15):=by congr 1;ring
  have F:exp ((sqrt 15)⁻¹*φ)=exp (φ/sqrt 15):=by congr 1;ring
  rw [F]
  unfold canonicalV
  have p:exp (2*φ/sqrt 15)=exp (φ/sqrt 15)*exp (φ/sqrt 15):=by rw [←exp_add];congr 1;ring
  have q:exp (-4*φ/sqrt 15)=exp (-5*φ/sqrt 15)*exp (φ/sqrt 15):=by rw [←exp_add];congr 1;ring
  have r:exp (-10*φ/sqrt 15)=exp (-5*φ/sqrt 15)*exp (-5*φ/sqrt 15):=by rw [←exp_add];congr 1;ring
  rw [p,q,r]
  ring
def Vjet(n:ℕ)(φ:ℝ):ℝ:= -15/2*(2/sqrt 15)^n*exp (2*φ/sqrt 15)-
  5*(-4/sqrt 15)^n*exp (-4*φ/sqrt 15)+(-10/sqrt 15)^n*exp (-10*φ/sqrt 15)/2
theorem actual_Vjet(n:ℕ)(φ:ℝ):HasDerivAt (Vjet n) (Vjet (n+1) φ) φ:=by
  have H(k:ℝ):HasDerivAt (fun u:ℝ=>exp (k*u/sqrt 15)) (k/sqrt 15*exp (k*φ/sqrt 15)) φ:=by
    have A:=(((hasDerivAt_id' φ).const_mul k).div_const (sqrt 15)).exp
    simpa [mul_comm] using A
  have J:=(((H 2).const_mul (-15/2*(2/sqrt 15)^n)).sub ((H (-4)).const_mul (5*(-4/sqrt 15)^n))).add
     (((H (-10)).const_mul ((-10/sqrt 15)^n)).div_const 2)
  apply J.congr_deriv
  unfold Vjet
  rw [pow_succ,pow_succ,pow_succ]
  ring
theorem actual_cubic_vertex:
    Vjet 0=potential ∧ Vjet 1 0=0 ∧ Vjet 2 0= -4 ∧ Vjet 3 0= -16/sqrt 15:=by
  have S:sqrt (15:ℝ)^2=15:=sq_sqrt (by norm_num)
  have z:sqrt (15:ℝ)≠0:=(sqrt_pos.mpr (by norm_num)).ne'
  refine ⟨?_,?_,?_,?_⟩
  · funext φ;rw [actual_potential];simp [Vjet,canonicalV]
  · norm_num [Vjet];field_simp [z] <;>ring
  · norm_num [Vjet];field_simp [z] <;>nlinarith
  · norm_num [Vjet];field_simp [z] <;>nlinarith
#print axioms determinant_one
#print axioms actual_eigentangent
#print axioms actual_canonical_kinetic
#print axioms actual_potential
#print axioms actual_Vjet
#print axioms actual_cubic_vertex
end AdS5CFT4.Gauge.ThermalCubic
