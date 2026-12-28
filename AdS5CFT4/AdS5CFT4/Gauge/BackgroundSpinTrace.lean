import AdS5CFT4.SUSY.SchurAdS5Gamma
import Mathlib.LinearAlgebra.Matrix.Trace
/-! Reuse the four actual anticommuting Euclidean spin matrices, with no
radial dynamics. Trace identities in the four-component Dirac representation
are derived by Clifford algebra and genuine finite matrix trace. -/
noncomputable section
namespace AdS5CFT4.Gauge.Background
open Matrix AdS5CFT4.SUSY.SchurKK
abbrev V:=Fin 4
def g (i:V):Mat:=Γ (Fin.castSucc i)
def δ(i j:V):ℂ:=if i=j then 1 else 0
theorem g_square(i:V):g i*g i=1:=gamma_square _
theorem g_cliff(i j:V):g i*g j+g j*g i=(2*δ i j) • (1:Mat):=by
  by_cases h:i=j
  · subst j;rw [g_square];simp [δ,two_smul]
  · have J:Fin.castSucc i≠Fin.castSucc j:=by intro e;exact h (Fin.castSucc_injective _ e)
    simpa [g,δ,h,J] using gamma_cliff (Fin.castSucc i) (Fin.castSucc j)
theorem scalar_trace(i j:V):trace (g i*g j)=4*δ i j:=by
  have H:=congrArg Matrix.trace (g_cliff i j)
  rw [Matrix.trace_add, Matrix.trace_mul_comm (g j) (g i)] at H
  simp [Matrix.trace_smul,Matrix.trace_one] at H
  linear_combination H/2

theorem four_trace(i j k l:V):trace (g i*g j*g k*g l)=
    4*(δ i j*δ k l-δ i k*δ j l+δ i l*δ j k):=by
  have H:=congrArg (fun X:Mat=>trace (X*g k*g l)) (g_cliff i j)
  have I:=congrArg (fun X:Mat=>trace (g j*X*g l)) (g_cliff i k)
  have J:=congrArg (fun X:Mat=>trace (g j*g k*X)) (g_cliff i l)
  simp only [add_mul,mul_add,Matrix.trace_add,Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_one,
    Matrix.trace_smul,smul_eq_mul,scalar_trace,mul_assoc] at H I J
  have C:trace (g j*(g k*(g l*g i)))=trace (g i*(g j*(g k*g l))):=by
    simp only [←mul_assoc]
    rw [Matrix.trace_mul_comm _ (g i)]
    simp only [mul_assoc]
  rw [C] at J
  simp only [mul_assoc] at J ⊢
  linear_combination (H-I+J)/2
#print axioms four_trace
end AdS5CFT4.Gauge.Background
