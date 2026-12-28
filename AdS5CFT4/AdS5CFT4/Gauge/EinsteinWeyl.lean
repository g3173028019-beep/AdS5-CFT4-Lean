import AdS5CFT4.Gauge.AnomalyLedger
import AdS5CFT4.Gauge.StressTrace
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # Five-dimensional Einstein logarithm versus four-dimensional Weyl coefficients

We do not postulate a=c (or the value of either coefficient). Inputs: the
displayed low-order Fefferman–Graham Einstein/Jacobi coefficient equations
in a normal orthonormal boundary frame, the ordinary Einstein on-shell action
prefactor, and the standard identification of its logarithmic response in a
scheme with the removable □R term subtracted. Calculating a bulk partition
function, extending an arbitrary global filling, matter, higher derivatives and
bulk loops are *not* part of this implication. No relation between L,G₅ and
N is used here. See Henningson–Skenderis, arXiv:hep-th/9806087.
-/
namespace AdS5CFT4.Gauge.Einstein
noncomputable section
open scoped BigOperators

abbrev BoundaryMatrix := Matrix Space Space ℝ
def ricSq (ric : BoundaryMatrix) := (ric*ric).trace
def weylSq (riemSq : ℝ) (ric : BoundaryMatrix) :=
  riemSq - 2*ricSq ric + ric.trace^2/3
def euler4 (riemSq : ℝ) (ric : BoundaryMatrix) :=
  riemSq - 4*ricSq ric + ric.trace^2

/-- In ρ=z², the tangent boundary metric is I+ρ h+ρ²k+...
and the volume ratio starts 1+ρ v₂+ρ² v₄. A trace-free log
obstruction at order ρ² does not enter these trace equations. -/
structure FGJet (ric : BoundaryMatrix) where
  h : BoundaryMatrix
  k : BoundaryMatrix
  v2 : ℝ
  v4 : ℝ
  einstein_h : h = (-1/2 : ℝ) • (ric - (ric.trace/6) • 1)
  einstein_k_trace : k.trace = (h*h).trace/4
  jacobi0 : 2*v2=h.trace
  jacobi1 : 4*v4=2*k.trace - (h*h).trace + v2*h.trace

private theorem trI : (1 : BoundaryMatrix).trace = 4 := by simp [Matrix.trace_one, Space]
private theorem trace_h (ric : BoundaryMatrix) (b : FGJet ric) : b.h.trace = -ric.trace/6 := by
  rw [b.einstein_h, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_smul,trI]
  simp only [smul_eq_mul]; ring

private theorem trace_h2 (ric : BoundaryMatrix) (b : FGJet ric) :
    (b.h*b.h).trace = ricSq ric/4 - ric.trace^2/18 := by
  rw [b.einstein_h]
  simp only [Matrix.smul_mul,Matrix.mul_smul,sub_mul,mul_sub,Matrix.trace_smul,Matrix.trace_sub,
    one_mul,mul_one,smul_eq_mul,trI,ricSq]
  ring

theorem vol_log (ric : BoundaryMatrix) (b : FGJet ric) :
    b.v4 = -(ricSq ric - ric.trace^2/3)/32 := by
  have tr := trace_h ric b
  have t2 := trace_h2 ric b
  have v := b.jacobi0
  rw [tr] at v
  have h := b.jacobi1
  rw [b.einstein_k_trace,t2,tr,show b.v2 = -ric.trace/12 by linarith] at h
  linarith

def logResponse (L G : ℝ) {ric : BoundaryMatrix} (b : FGJet ric) :=
  -L^3 / (2*Real.pi*G) * b.v4

def anomaly (a c riemSq : ℝ) (ric : BoundaryMatrix) :=
  (c*weylSq riemSq ric - a*euler4 riemSq ric)/(16*Real.pi^2)

theorem einstein_log_response (L G : ℝ) (hG : G ≠ 0) (s : ℝ) (ric : BoundaryMatrix)
    (b : FGJet ric) :
    logResponse L G b =
      anomaly (Real.pi*L^3/(8*G)) (Real.pi*L^3/(8*G)) s ric := by
  rw [logResponse,vol_log]
  unfold anomaly weylSq euler4
  field_simp [Real.pi_ne_zero,hG]
  <;> ring

/-- Curvature in orthogonal two-planes. `K a b` is the sectional curvature
of their plane. This models the exact algebraic curvature tensors of unit S⁴
and of S²×R² used to separate Euler and Weyl coefficients. -/
def sectionalR (K : Space → Space → ℝ) (a b c d : Space) :=
  K a b * ((delta a c : ℝ)*delta b d - delta a d*delta b c)
def sectionRic (K : Space → Space → ℝ) : BoundaryMatrix :=
  fun b d => ∑ a : Space, sectionalR K a b a d
def sectionRiemSq (K : Space → Space → ℝ) :=
  ∑ a : Space, ∑ b : Space, ∑ c : Space, ∑ d : Space, (sectionalR K a b c d)^2
def sphereK (a b : Space) : ℝ := if a=b then 0 else 1
def cylinderK (a b : Space) : ℝ := if (a=0 ∧ b=1) ∨ (a=1 ∧ b=0) then 1 else 0

private theorem sphereRic : sectionRic sphereK = (3:ℝ) • 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [sectionRic,sectionalR,sphereK,delta,Fin.sum_univ_four,Matrix.one_apply]
private theorem cylinderRic : sectionRic cylinderK = Matrix.diagonal ![1,1,0,0] := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [sectionRic,sectionalR,cylinderK,delta,Fin.sum_univ_four,Matrix.diagonal_apply]
private theorem norm_sphere : sectionRiemSq sphereK = 24 := by
  norm_num [sectionRiemSq,sectionalR,sphereK,delta,Fin.sum_univ_four]
private theorem norm_cylinder : sectionRiemSq cylinderK = 4 := by
  norm_num [sectionRiemSq,sectionalR,cylinderK,delta,Fin.sum_univ_four]

theorem two_invariant_probes :
    (weylSq (sectionRiemSq sphereK) (sectionRic sphereK),
      euler4 (sectionRiemSq sphereK) (sectionRic sphereK)) = (0,24) ∧
    (weylSq (sectionRiemSq cylinderK) (sectionRic cylinderK),
      euler4 (sectionRiemSq cylinderK) (sectionRic cylinderK)) = (4/3,0) := by
  rw [sphereRic,cylinderRic,norm_sphere,norm_cylinder]
  norm_num [weylSq,euler4,ricSq,Matrix.trace,Matrix.diag,Matrix.mul_apply,Matrix.diagonal_apply,
    Fin.sum_univ_four]

/-- It suffices to identify the log response on these two independent boundary
curvature profiles. Neither Ricci-flat space by itself nor one profile determines
both coefficients. No holographic N-normalization is an assumption. -/
theorem identify_coefficients (L G : ℝ) (hG : G ≠ 0) (a c : ℝ)
    (bS : FGJet (sectionRic sphereK)) (bP : FGJet (sectionRic cylinderK))
    (sph : anomaly a c (sectionRiemSq sphereK) (sectionRic sphereK) = logResponse L G bS)
    (prod : anomaly a c (sectionRiemSq cylinderK) (sectionRic cylinderK) = logResponse L G bP) :
    a = Real.pi*L^3/(8*G) ∧ c = Real.pi*L^3/(8*G) := by
  rw [einstein_log_response L G hG (sectionRiemSq sphereK)] at sph
  rw [einstein_log_response L G hG (sectionRiemSq cylinderK)] at prod
  obtain ⟨S,P⟩ := two_invariant_probes
  unfold anomaly at sph prod
  rw [(Prod.mk.inj S).1,(Prod.mk.inj S).2] at sph
  rw [(Prod.mk.inj P).1,(Prod.mk.inj P).2] at prod
  field_simp [Real.pi_ne_zero,hG] at sph prod ⊢
  constructor <;> linarith

#print axioms vol_log
#print axioms identify_coefficients
end
end AdS5CFT4.Gauge.Einstein
