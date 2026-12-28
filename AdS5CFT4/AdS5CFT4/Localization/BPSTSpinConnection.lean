import AdS5CFT4.Localization.BPSTClifford
import AdS5CFT4.Localization.BlackStringCartan
import Mathlib.Analysis.Calculus.VectorField
/-! # Deriving the Poincaré spin-connection contribution
Use actual vector fields on the open upper half-space. Metric compatibility
and torsion-free Cartan coefficients are reused, with qᵢ=−1 for the
horospherical AdS frame. No black-hole curvature or flux input is used. -/
open Matrix Real
open scoped BigOperators
noncomputable section
namespace AdS5CFT4.Localization.BPSTSpinConnection
open BPSTClifford BlackStringCartan
abbrev V:=I→ℝ
def e (i:I) : V→L[ℝ] V:=(ContinuousLinearMap.proj none).smulRight (Pi.single i (1:ℝ))
def metric (x u v:V):=(∑j,u j*v j)/(x none)^2
private theorem ev (x:V) (i j:I) : e i x j=if j=i then x none else 0 := by
  by_cases H:j=i <;>simp [e,Pi.single_apply,H,eq_comm]
theorem frame (x:V) (h:0<x none) (i j:I) :
    metric x (e i x) (e j x)=(if i=j then 1 else 0) ∧
    VectorField.lieBracket ℝ (e i) (e j) x=∑k,bracket (fun _ ↦ -1) i j k •e k x := by
  constructor
  · unfold metric;simp_rw [ev,ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true]
    by_cases H:i=j <;>simp [H,h.ne',←sq]
  · rw [VectorField.lieBracket,(e j).fderiv,(e i).fderiv]
    ext k
    cases i <;>cases j <;>cases k <;>simp [bracket,Fintype.sum_option,Pi.smul_apply,Pi.sub_apply,ev,ite_smul,
      Finset.sum_apply,Finset.sum_ite_eq',Finset.sum_ite_eq,eq_comm] <;>split_ifs <;>simp
def gam : I→Mat | none=>gz | some i=>g i
def spin (i:I):Mat := (1/4:ℝ) •∑b:I,∑c:I, omega (fun _ ↦ -1) i b c • (gam c*gam b)
theorem levi (a b c:I) : omega (fun _ ↦ -1) a b c+omega (fun _ ↦ -1) a c b=0 ∧
    omega (fun _ ↦ -1) a b c-omega (fun _ ↦ -1) b a c=bracket (fun _ ↦ -1) a b c :=
  ⟨metric_connection _ _ _ _,torsion _ _ _ _⟩
private theorem anti (i:Fin 4) : gz*g i= -(g i*gz) := by
  unfold gz g;rw [Matrix.fromBlocks_multiply,Matrix.fromBlocks_multiply,Matrix.fromBlocks_neg];simp
theorem lifted (i:Fin 4) : spin (some i)=(-1/2:ℝ) • (g i*gz) := by
  simp [spin,Fintype.sum_option,omega,gam,ite_smul,eq_comm,anti] <;> module
theorem contribution : (∑i:I,gam i*spin i)=(-2:ℝ) •gz := by
  have H:spin none=0 := by simp [spin,Fintype.sum_option,omega]
  rw [Fintype.sum_option];simp_rw [H,lifted,gam,mul_zero,zero_add,Matrix.mul_smul,←Matrix.mul_assoc,gg,Matrix.one_mul,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin];module
#print axioms frame
#print axioms contribution
end AdS5CFT4.Localization.BPSTSpinConnection

