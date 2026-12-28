import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic
/-! Explicit Dirac spin trace for the canonical Belinfante Txy pair
vertex (standard Gaussian spin projectors as physical input). -/
noncomputable section
namespace AdS5CFT4.Moduli.CoulombShearDirac
open Matrix Complex
abbrev B2 := Matrix (Fin 2) (Fin 2) ℂ
abbrev B4 := Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ
def K (x y z:ℂ) : B2 := !![z,x-I*y;x+I*y,-z]
def A (x y:ℂ) : B2 := K y x 0
def d (c:ℂ) : B2 := c • (1:B2)
def particle (E m x y z:ℂ):B4:=fromBlocks (d (E+m)) (-K x y z) (K x y z) (d (m-E))
def antiparticle (E m x y z:ℂ):B4:=fromBlocks (d (E-m)) (K x y z) (-K x y z) (d (-E-m))
def gammaStress(x y:ℂ):B4:=fromBlocks 0 (A x y) (-A x y) 0
lemma particle_stress (E m x y z:ℂ):particle E m x y z*gammaStress x y=
  fromBlocks (K x y z*A x y) ((E+m) • A x y) ((E-m) • A x y) (K x y z*A x y):=by
  simp [particle,gammaStress,d,fromBlocks_multiply,smul_mul_assoc,smul_neg,neg_smul,sub_eq_add_neg,add_comm]
  rw [←neg_smul]
  congr 1 <;> ring
lemma antiparticle_stress (E m x y z:ℂ):antiparticle E m x y z*gammaStress x y=
 fromBlocks (-(K x y z*A x y)) ((E-m) • A x y) ((E+m) • A x y) (-(K x y z*A x y)):=by
  simp [antiparticle,gammaStress,d,fromBlocks_multiply,smul_mul_assoc,smul_neg,neg_smul,sub_eq_add_neg,add_comm]
  rw [←neg_smul]
  congr 1 <;> ring
lemma trace_AA (x y:ℂ):trace (A x y*A x y)=2*(x^2+y^2):=by
 simp [A,K,Matrix.trace,Matrix.diag,Matrix.mul_apply,Fin.sum_univ_two]
 ring_nf
 simp [Complex.I_sq] <;>ring
lemma trace_KAKA (x y z:ℂ):trace ((K x y z*A x y)*(K x y z*A x y))=
 2*(8*x^2*y^2-(x^2+y^2+z^2)*(x^2+y^2)):=by
 simp [A,K,Matrix.trace,Matrix.diag,Matrix.mul_apply,Fin.sum_univ_two]
 ring_nf
 simp [Complex.I_sq] <;>ring
/-- Gamma-stress vertex is gammaStress/2; its squared spin sum is the trace/4. -/
def spinTrace (E m x y z:ℂ):ℂ:=trace ((particle E m x y z*gammaStress x y)*(antiparticle E m x y z*gammaStress x y))/4
theorem actual_dirac_stress_trace (E m x y z:ℂ):
 spinTrace E m x y z=(E^2+x^2+y^2+z^2+m^2)*(x^2+y^2)-8*x^2*y^2:=by
  unfold spinTrace
  rw [particle_stress,antiparticle_stress,fromBlocks_multiply,trace_fromBlocks]
  simp [Matrix.trace_add,Matrix.trace_neg,smul_mul_assoc,mul_smul_comm,smul_smul,smul_eq_mul,trace_AA,trace_KAKA]
  ring
def spinIntensity (E m x y z:ℝ):ℝ:=(spinTrace E m x y z).re
theorem actual_intensity (E m x y z:ℝ)(h:E^2=m^2+x^2+y^2+z^2):
 spinIntensity E m x y z=2*E^2*(x^2+y^2)-8*x^2*y^2:=by
  unfold spinIntensity
  rw [actual_dirac_stress_trace]
  have A:(E:ℂ)^2+(x:ℂ)^2+(y:ℂ)^2+(z:ℂ)^2+(m:ℂ)^2=2*(E:ℂ)^2:=by exact_mod_cast (show E^2+x^2+y^2+z^2+m^2=2*E^2 by linarith)
  rw [A]
  have C : 2*(E:ℂ)^2*((x:ℂ)^2+(y:ℂ)^2)-8*(x:ℂ)^2*(y:ℂ)^2 = ((2*E^2*(x^2+y^2)-8*x^2*y^2:ℝ):ℂ) := by push_cast; ring
  rw [C,Complex.ofReal_re]
#print axioms actual_dirac_stress_trace
#print axioms actual_intensity
end AdS5CFT4.Moduli.CoulombShearDirac
