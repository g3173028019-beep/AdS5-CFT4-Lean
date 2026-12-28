import AdS5CFT4.SUSY.MeasuredStressExchange
import AdS5CFT4.SUSY.PhysicalWardSources

/-! # SU(2) singlet, triplet and quintet of the true twisted Wick polynomial
Project the surviving polarization root b on the affine SU(2) invariant
tensors. The resulting rational germs and their low Taylor coefficients
come from the actual normalized four point function, not from prescribing
the answer for protected OPE data. ξ=1/c, but here it can be any complex
parameter. The extension from the measured Wick reference to an interacting
theory uses equality of its protected Ward restriction as physical input. -/
noncomputable section
namespace AdS5CFT4.SUSY.CurrentWard
open AdS5CFT4.Protected AdS5CFT4.SUSY.StressChiral AdS5CFT4.SUSY.Blocks
open Filter
open scoped Topology ENNReal

def P1 (_b:ℂ) : ℂ := 1/3
def P3 (b:ℂ) := ((b-1)^2-b^2)/2
def P5 (b:ℂ) := ((b-1)^2+b^2)/2-1/3
def tensorValue (A B C b:ℂ) := P1 b*A+P3 b*B+P5 b*C

def jet1 (ξ z:ℂ) := ((2-2*ξ)*(1-z)+z^2)/(1-z)^2
def jet3 (ξ z:ℂ) := (2-z)*(z^2-ξ*(1-z))/(1-z)^2
def jet5 (ξ z:ℂ) := ((1-z)^2+1+ξ*(1-z))/(1-z)^2
def singlet (ξ z:ℂ) := 3+z^2*jet1 ξ z
def triplet (ξ z:ℂ) := z*jet3 ξ z
def quintet (ξ z:ℂ) := z^2*jet5 ξ z

theorem project (H:ℂ→ℂ→ℂ) (ξ:ℂ) {w z:ℂ} (wn:w≠0) (w1:w≠1) (z1:z≠1) (b:ℂ) :
    Ward2222.candidate H ξ w z w⁻¹ b=tensorValue (singlet ξ z) (triplet ξ z) (quintet ξ z) b := by
  rw [Ward2222.twisted_value _ _ wn w1 z1]
  unfold tensorValue P1 P3 P5 singlet triplet quintet jet1 jet3 jet5 StressWick.free
  field_simp [sub_ne_zero.mpr z1.symm];ring

theorem unique_projection {A B C A' B' C':ℂ} (E:∀b,tensorValue A B C b=tensorValue A' B' C' b) :
    A=A' ∧ B=B' ∧ C=C' := by
  have x:=E 0;have y:=E 1;have z:=E 2
  norm_num [tensorValue,P1,P3,P5] at x y z
  exact ⟨by linear_combination (3/2:ℂ)*(x+y)-(z-y-y+x)/4,by linear_combination x-y,by linear_combination (x-2*y+z)/2⟩

theorem jets (ξ:ℂ) :
    ContinuousAt (jet1 ξ) 0 ∧ ContinuousAt (jet3 ξ) 0 ∧ ContinuousAt (jet5 ξ) 0 ∧
    jet1 ξ 0=2-2*ξ ∧ jet3 ξ 0= -2*ξ ∧ jet5 ξ 0=2+ξ := by
  unfold jet1 jet3 jet5
  refine ⟨by fun_prop (disch:=norm_num),by fun_prop (disch:=norm_num),by fun_prop (disch:=norm_num),?_,?_,?_⟩ <;> ring

#print axioms project
#print axioms unique_projection
end AdS5CFT4.SUSY.CurrentWard
