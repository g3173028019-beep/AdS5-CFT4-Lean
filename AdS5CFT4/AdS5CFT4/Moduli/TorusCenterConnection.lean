import AdS5CFT4.Moduli.VectorHiggs
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-! Actual selected constant Cartan curvature on a unit-coordinate
four-torus, universal-cover gauge potential and original local
Hermitian Yang–Mills derivatives. The periodic transition functions
and PSU(N) center obstruction are separate; no instanton moduli
space or quantum sum over bundles is assumed. -/
noncomputable section
namespace AdS5CFT4.Moduli.TorusCenter
open Matrix Finset
open scoped BigOperators

abbrev X:=Fin 4→ℝ
abbrev Charges(N:ℕ):=Fin N→ℝ

def diagCharge {N:ℕ}(u:Charges N):Color N:=diagonal fun a=>(u a:ℂ)

def A {N:ℕ}(u v:Charges N)(x:X)(μ:Fin 4):Color N:=
  if μ=1 then (2*Real.pi*x 0:ℝ) • diagCharge u else
  if μ=3 then (2*Real.pi*x 2:ℝ) • diagCharge v else 0

def derivative {N:ℕ}(u v:Charges N)(μ ν:Fin 4):Color N:=
  if μ=0 ∧ ν=1 then (2*Real.pi:ℝ) • diagCharge u else
  if μ=2 ∧ ν=3 then (2*Real.pi:ℝ) • diagCharge v else 0

def F {N:ℕ}(u v:Charges N)(x:X)(μ ν:Fin 4):Color N:=
  derivative u v μ ν-derivative u v ν μ-Complex.I • bracket (A u v x μ) (A u v x ν)

theorem real_charge_hermitian {N:ℕ}(u:Charges N):
    (diagCharge u).IsHermitian:=by
  ext a b
  by_cases h:a=b
  · subst b; simp [diagCharge,Matrix.conjTranspose_apply]
  · simp [diagCharge,Matrix.conjTranspose_apply,h,Ne.symm h]

theorem actual_A_derivative {N:ℕ}(u v:Charges N)(x:X)(μ ν:Fin 4)(a b:Fin N):
    HasDerivAt (fun z:ℝ=>A u v (Function.update x μ z) ν a b)
      (derivative u v μ ν a b) (x μ):=by
  fin_cases μ <;> fin_cases ν <;>
    simp only [A,derivative,Fin.isValue,show (1:Fin 4)≠3 by decide] <;>
    norm_num [Function.update_apply,Matrix.smul_apply,Complex.real_smul] <;>
    first
    | exact hasDerivAt_const _ _
    | simpa [mul_assoc,Complex.ofReal_mul] using
        (((hasDerivAt_id _).const_mul (2*Real.pi)).ofReal_comp.mul_const (diagCharge u a b))
    | simpa [mul_assoc,Complex.ofReal_mul] using
        (((hasDerivAt_id _).const_mul (2*Real.pi)).ofReal_comp.mul_const (diagCharge v a b))

theorem A_commute {N:ℕ}(u v:Charges N)(x:X)(μ ν:Fin 4):
    bracket (A u v x μ) (A u v x ν)=0:=by
  have C:(diagCharge u)*(diagCharge v)=(diagCharge v)*(diagCharge u):=by
    simp [diagCharge,Matrix.diagonal_mul_diagonal,mul_comm]
  have D:(diagCharge v)*(diagCharge u)=(diagCharge u)*(diagCharge v):=C.symm
  unfold A bracket
  split_ifs <;> simp [Matrix.smul_mul,Matrix.mul_smul,C,smul_smul,mul_comm]

theorem actual_curvature {N:ℕ}(u v:Charges N)(x:X)(μ ν:Fin 4):
    F u v x μ ν=derivative u v μ ν-derivative u v ν μ:=by
  rw [F,A_commute,smul_zero,sub_zero]

theorem F_blocks {N:ℕ}(u v:Charges N)(x:X):
    F u v x 0 1=(2*Real.pi:ℝ)•diagCharge u ∧
    F u v x 2 3=(2*Real.pi:ℝ)•diagCharge v ∧
    F u v x 0 2=0 ∧ F u v x 0 3=0 ∧
    F u v x 1 2=0 ∧ F u v x 1 3=0:=by
  simp [actual_curvature,derivative]

theorem F_antisymmetric {N:ℕ}(u v:Charges N)(x:X)(μ ν:Fin 4):
    F u v x μ ν= -F u v x ν μ:=by
  rw [actual_curvature,actual_curvature]
  abel

def mean {N:ℕ}(u:Charges N):ℝ := (∑a,u a)/(N:ℝ)
def centered {N:ℕ}(u:Charges N):Charges N:=fun a=>u a-mean u

theorem centered_sum {N:ℕ}(hp:0<N)(u:Charges N):∑a,centered u a=0:=by
  unfold centered mean
  rw [sum_sub_distrib]
  simp
  field_simp [show (N:ℝ)≠0 by exact_mod_cast hp.ne'] <;>ring

theorem projected_diag {N:ℕ}(u:Charges N):
    diagCharge (centered u)=diagCharge u-(mean u:ℂ)•(1:Color N):=by
  ext a b
  by_cases h:a=b
  · subst b; simp [diagCharge,centered,Matrix.one_apply]
  · simp [diagCharge,centered,Matrix.one_apply,h]

theorem center_projection_F {N:ℕ}(u v:Charges N)(x:X)(μ ν:Fin 4):
    F (centered u) (centered v) x μ ν=
      F u v x μ ν - ((F u v x μ ν).trace/(N:ℂ)) • (1:Color N):=by
  have H(w:Charges N):(diagCharge w).trace=(∑a,w a:ℝ):=by
    simp [diagCharge,Matrix.trace_diagonal]
  -- each curvature block is a diagonal matrix, including the zero blocks.
  rw [actual_curvature,actual_curvature]
  fin_cases μ <;> fin_cases ν <;>
    simp [derivative,projected_diag,H,mean,Matrix.trace_smul,Matrix.smul_apply,
      smul_eq_mul,Complex.real_smul] <;>
    ext a b <;> simp [Matrix.smul_apply,smul_eq_mul,Complex.real_smul] <;>ring

#print axioms actual_A_derivative
#print axioms actual_curvature
#print axioms centered_sum
#print axioms center_projection_F
end AdS5CFT4.Moduli.TorusCenter
