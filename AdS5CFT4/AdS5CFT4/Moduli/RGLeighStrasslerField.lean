import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic
/-! Actual holomorphic finite-colour tree superpotential of three
adjoint chiral fields with one massive, followed by its exact
algebraic F-term elimination. For the interacting Leigh–Strassler
fixed point, an SU(2)-invariant R assignment and the exact N=1
't Hooft anomaly formulas are physical inputs. This file proves
the trace pairing, the superpotential elimination and the
independent finite-adjoint-dimension anomaly ratio. It does not
prove quantum fixed-point existence. -/
noncomputable section
namespace AdS5CFT4.Moduli.RGWall.LeighStrassler
open Matrix
abbrev Adj(N:ℕ):=Matrix (Fin N) (Fin N) ℂ
def bracket {N:ℕ}(X Y:Adj N):Adj N:=X*Y-Y*X
def superpot {N:ℕ}(m:ℂ)(X Y Z:Adj N):ℂ:=
    Matrix.trace (bracket X Y*Z)+m/2*Matrix.trace (Z*Z)
def Fterm {N:ℕ}(m:ℂ)(X Y Z:Adj N):Adj N:=bracket X Y+m•Z
theorem actual_variation {N:ℕ}(m t:ℂ)(X Y Z H:Adj N):
    superpot m X Y (Z+t•H)=superpot m X Y Z+t*Matrix.trace (Fterm m X Y Z*H)+
      t^2*(m/2)*Matrix.trace (H*H):=by
  simp [superpot,Fterm,Matrix.mul_add,Matrix.add_mul,Matrix.trace_add,
    Matrix.trace_smul,smul_mul_assoc,mul_smul_comm,smul_eq_mul]
  rw [Matrix.trace_mul_comm H Z];ring
theorem stationary_iff {N:ℕ}(m:ℂ)(X Y Z:Adj N):
    (∀H:Adj N,Matrix.trace (Fterm m X Y Z*H)=0) ↔ Fterm m X Y Z=0:=by
  rw [Matrix.ext_iff_trace_mul_right];simp
def Zsolve {N:ℕ}(m:ℂ)(X Y:Adj N):Adj N:=(-m⁻¹)•bracket X Y
theorem actual_eliminate {N:ℕ}{m:ℂ}(mp:m≠0)(X Y Z:Adj N):
    Fterm m X Y Z=0 ↔ Z=Zsolve m X Y:=by
  constructor
  · intro h
    have e:m•Z= -bracket X Y:=eq_neg_of_add_eq_zero_right (by simpa [Fterm,add_comm] using h)
    have e':m⁻¹•(m•Z)=m⁻¹•(-bracket X Y):=congrArg (fun T:Adj N=>m⁻¹•T) e
    rw [smul_smul,inv_mul_cancel₀ mp,one_smul,smul_neg,←neg_smul] at e'
    exact e'
  · rintro rfl
    unfold Zsolve Fterm
    rw [smul_smul,show m*(-m⁻¹)= -1 by field_simp [mp] <;>ring]
    simp
theorem true_quartic {N:ℕ}{m:ℂ}(mp:m≠0)(X Y:Adj N):
    superpot m X Y (Zsolve m X Y)= -(1/(2*m))*Matrix.trace (bracket X Y*bracket X Y):=by
  simp [superpot,Zsolve,smul_mul_assoc,mul_smul_comm,Matrix.trace_smul,smul_eq_mul]
  field_simp [mp] <;>ring
/-- The two equal R charges at the interacting SU(2)-invariant
quartic fixed point are determined by R(W)=2. Equivalently the
mixed gauge-R anomaly vanishes with the adjoint gaugino. -/
theorem R_assignment(r:ℝ):4*r=2 ↔ 1+2*(r-1)=0:=by constructor <;>intro h <;>linarith
theorem R_unique {r:ℝ}(h:4*r=2):r=1/2:=by linarith
def UVr:Fin 4→ℝ:=![1,-1/3,-1/3,-1/3]
def IRr:Fin 3→ℝ:=![1,-1/2,-1/2]
def traceR {n:ℕ}(d:ℝ)(charges:Fin n→ℝ):ℝ:=d*∑i,charges i
def traceR3 {n:ℕ}(d:ℝ)(charges:Fin n→ℝ):ℝ:=d*∑i,charges i^3
def aAnomaly {n:ℕ}(d:ℝ)(charges:Fin n→ℝ):ℝ:=3/32*(3*traceR3 d charges-traceR d charges)
def cAnomaly {n:ℕ}(d:ℝ)(charges:Fin n→ℝ):ℝ:=1/32*(9*traceR3 d charges-5*traceR d charges)
theorem UV_anomalies(d:ℝ):traceR d UVr=0 ∧ traceR3 d UVr=8*d/9 ∧
    aAnomaly d UVr=d/4 ∧ cAnomaly d UVr=d/4:=by
  norm_num [traceR,traceR3,aAnomaly,cAnomaly,UVr,Fin.sum_univ_succ] <;> (repeat' constructor <;> ring <;> simp)
theorem IR_anomalies(d:ℝ):traceR d IRr=0 ∧ traceR3 d IRr=3*d/4 ∧
    aAnomaly d IRr=27*d/128 ∧ cAnomaly d IRr=27*d/128:=by
  norm_num [traceR,traceR3,aAnomaly,cAnomaly,IRr,Fin.sum_univ_succ] <;> (repeat' constructor <;> ring <;> simp)
theorem field_ratio(d:ℝ):aAnomaly d IRr=27/32*aAnomaly d UVr ∧
    cAnomaly d IRr=27/32*cAnomaly d UVr:=by
  rw [(UV_anomalies d).2.2.1,(UV_anomalies d).2.2.2,
    (IR_anomalies d).2.2.1,(IR_anomalies d).2.2.2];constructor <;>ring
#print axioms actual_variation
#print axioms stationary_iff
#print axioms actual_eliminate
#print axioms true_quartic
#print axioms field_ratio
end AdS5CFT4.Moduli.RGWall.LeighStrassler
