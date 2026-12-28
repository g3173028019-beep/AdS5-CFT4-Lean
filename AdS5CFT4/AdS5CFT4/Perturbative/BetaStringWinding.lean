import AdS5CFT4.Perturbative.BetaStringHamiltonian
import AdS5CFT4.Perturbative.BetaTwistBoundary
import AdS5CFT4.Perturbative.BetaOneImpurity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
/-! # Actual integrated TsT angle shift and charge-dependent trace phase

At fixed worldsheet time on the S³ regular chart, p_i is the momentum
density from the previously derived Polyakov Legendre transform with
overall tension 1/(2πα′) removed. The physical charge is therefore the
integral divided by 2πα′. The established TsT Hamiltonian replacement
of spatial derivatives is integrated before identifying phases. The
bulk/gauge coupling convention γ=β/α′ and J_i=letter counts is the
usual holographic dictionary input; no state-spectrum equality assumed.
-/
noncomputable section
namespace AdS5CFT4.Perturbative.BetaString
open MeasureTheory intervalIntegral
open AdS5CFT4.Perturbative.Beta (charge nBit realBeta phase cyclic_phase)
open scoped Interval

def spin (α : ℝ) (p : ℝ → ℝ) : ℝ := (∫ t in 0..2*Real.pi,p t)/(2*Real.pi*α)

def angle1 (γ c : ℝ) (φ p : ℝ → ℝ) (s : ℝ) : ℝ :=
  φ s+c+γ*(∫ t in 0..s,p t)

def angle2 (γ c : ℝ) (φ p : ℝ → ℝ) (s : ℝ) : ℝ :=
  φ s+c-γ*(∫ t in 0..s,p t)

/-- The literal primitives have the exact derivatives used in the
Hamiltonian and momentum constraints. -/
theorem shifted_derivative (γ c s : ℝ) (φ ψ p r : ℝ → ℝ) (v w : ℝ)
    (hφ : HasDerivAt φ v s) (hψ : HasDerivAt ψ w s)
    (hp : Continuous p) (hr : Continuous r) :
    HasDerivAt (angle1 γ c φ r) (v+γ*r s) s ∧
    HasDerivAt (angle2 γ c ψ p) (w-γ*p s) s := by
  have H1 := integral_hasDerivAt_right (hr.intervalIntegrable 0 s) hr.stronglyMeasurable.stronglyMeasurableAtFilter hr.continuousAt
  have H2 := integral_hasDerivAt_right (hp.intervalIntegrable 0 s) hp.stronglyMeasurable.stronglyMeasurableAtFilter hp.continuousAt
  exact ⟨(hφ.add_const c).add (H1.const_mul γ),(hψ.add_const c).sub (H2.const_mul γ)⟩

theorem actual_winding (α β c1 c2 : ℝ) (φ ψ p r : ℝ → ℝ) (m n : ℤ)
    (ha : 0<α)
    (hφ : φ (2*Real.pi)-φ 0=2*Real.pi*m)
    (hψ : ψ (2*Real.pi)-ψ 0=2*Real.pi*n) :
    angle1 (β/α) c1 φ r (2*Real.pi)-angle1 (β/α) c1 φ r 0=
      2*Real.pi*(m+β*spin α r) ∧
    angle2 (β/α) c2 ψ p (2*Real.pi)-angle2 (β/α) c2 ψ p 0=
      2*Real.pi*(n-β*spin α p) := by
  have hπ : Real.pi≠0 := Real.pi_ne_zero
  constructor
  · unfold angle1 spin
    simp only [integral_same,mul_zero,add_zero]
    rw [show φ (2*Real.pi)+c1+β/α*(∫ t in 0..2*Real.pi,r t)-(φ 0+c1)=
      φ (2*Real.pi)-φ 0+β/α*(∫ t in 0..2*Real.pi,r t) by ring,hφ]
    field_simp [ha.ne',hπ] <;> ring
  · unfold angle2 spin
    simp only [integral_same,mul_zero,sub_zero]
    rw [show ψ (2*Real.pi)+c2-β/α*(∫ t in 0..2*Real.pi,p t)-(ψ 0+c2)=
      ψ (2*Real.pi)-ψ 0-β/α*(∫ t in 0..2*Real.pi,p t) by ring,hψ]
    field_simp [ha.ne',hπ] <;> ring

private theorem exp_winding (m : ℤ) (θ : ℝ) :
    Complex.exp ((2*Real.pi*m+θ:ℝ)*Complex.I)=Complex.exp (θ*Complex.I) := by
  push_cast
  rw [add_mul,Complex.exp_add,show (2*(Real.pi:ℂ)*(m:ℂ))*Complex.I=(m:ℂ)*(2*(Real.pi:ℂ)*Complex.I) by ring,
    Complex.exp_intCast_mul,Complex.exp_two_pi_mul_I,one_zpow,one_mul]

/-- The two orientation-dependent cyclic phase factors are exactly the
exponentiated angular monodromies, not merely the total q^L seam twist.
Here J₂=number of true letters, J₁=L−J₂, read at the same actual word.
-/
theorem actual_monodromy_phase (β : ℝ) (x : Bool) (v : AdS5CFT4.Perturbative.Word)
    (m n : ℤ) :
    realBeta β^(((v.length:ℤ)+1)*nBit x-charge (x::v)) =
      if x then Complex.exp ((2*Real.pi*(n-β*((v.length:ℤ)+1-charge (x::v))):ℝ)*Complex.I)
      else Complex.exp ((2*Real.pi*(m+β*charge (x::v)):ℝ)*Complex.I) := by
  rw [realBeta,←Complex.exp_intCast_mul]
  cases x
  · simp only [nBit,Bool.false_eq_true,if_false,mul_zero,zero_sub]
    rw [show 2*Real.pi*((m:ℝ)+β*(charge (false::v):ℝ))=
      2*Real.pi*(m:ℝ)+2*Real.pi*β*(charge (false::v):ℝ) by ring,exp_winding]
    congr 1
    push_cast
    ring
  · simp only [nBit,if_true,mul_one]
    simp only [Int.cast_add,Int.cast_sub,Int.cast_one,Int.cast_natCast]
    rw [show 2*Real.pi*((n:ℝ)-β*((v.length:ℝ)+1-(charge (true::v):ℝ)))=
      2*Real.pi*(n:ℝ)+(-(2*Real.pi*β)*((v.length:ℝ)+1-(charge (true::v):ℝ))) by ring,
      exp_winding]
    congr 1
    push_cast
    ring

theorem actual_string_color_phase (α β c1 c2 : ℝ) (φ ψ p r : ℝ → ℝ)
    (x : Bool) (v : AdS5CFT4.Perturbative.Word) (m n : ℤ) (ha : 0<α)
    (hφ : φ (2*Real.pi)-φ 0=2*Real.pi*m)
    (hψ : ψ (2*Real.pi)-ψ 0=2*Real.pi*n)
    (hJ1 : spin α p=((v.length:ℤ)+1-charge (x::v):ℤ))
    (hJ2 : spin α r=charge (x::v)) :
    phase (realBeta β) (v++[x])/phase (realBeta β) (x::v)=
      Complex.exp (((if x then angle2 (β/α) c2 ψ p (2*Real.pi)-angle2 (β/α) c2 ψ p 0
        else angle1 (β/α) c1 φ r (2*Real.pi)-angle1 (β/α) c1 φ r 0):ℝ)*Complex.I) := by
  have H := actual_winding α β c1 c2 φ ψ p r m n ha hφ hψ
  rw [hJ1,hJ2] at H
  have hn : realBeta β≠0 := Complex.exp_ne_zero _
  rw [cyclic_phase _ hn x v,actual_monodromy_phase β x v m n]
  cases x <;> simp [H.1,H.2]

#print axioms shifted_derivative
#print axioms actual_winding
#print axioms actual_monodromy_phase
#print axioms actual_string_color_phase
end AdS5CFT4.Perturbative.BetaString
