import AdS5CFT4.SUSY.BetaTsTSeedCount

/-! Selected local N=3 S-fold supercharge comparison, adjacent
to (but not a construction of) the N=4 AdS5/CFT4 background.
Given the physical duality half-phase h=a+ib of norm one,
rotate all three actual internal coordinate planes with the
same spin rotor a+bγ_iγ_j. Their physical angle is opposite
our rotor convention, as verified in TwistSpatialRotor.
The selected duality phase is h itself, not h². Then the
three actual spinors of charge −1/2 are fixed and the fourth
has phase h⁴. No global S-fold geometry is assumed. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.SFold
open SpatialTwist IIBSpin BetaSUSY

def hphase(a b:ℝ):ℂ:=(a:ℂ)+(b:ℂ)*Complex.I
def hbar(a b:ℝ):ℂ:=(a:ℂ)-(b:ℂ)*Complex.I
lemma unit_pair{a b:ℝ}(hu:a^2+b^2=1):hphase a b*hbar a b=1:=by
 unfold hphase hbar
 have H:((a:ℂ)^2+(b:ℂ)^2)=1:=by exact_mod_cast hu
 linear_combination H-(b:ℂ)^2*Complex.I_sq

def step(a b:ℝ)(i:Fin 3):M:=(a:ℂ) • (1:M)+(b:ℂ) • rB i
def combined(a b:ℝ):M:=hphase a b • (step a b 0*step a b 1*step a b 2)
lemma step_phys(a b:ℝ)(i:Fin 3):
 step a b i=IIBSpin.upper (fullRotor a b (first i) (second i)):=by
 unfold step fullRotor biv rB
 rw [show IIBSpin.upper ((a:ℂ) • (1:SphereSpin.Mat6)+(b:ℂ) • (SphereSpin.γ (first i)*SphereSpin.γ (second i)))=
   IIBSpin.upper ((a:ℂ) • (1:SphereSpin.Mat6))+IIBSpin.upper ((b:ℂ) • (SphereSpin.γ (first i)*SphereSpin.γ (second i))) by rfl,
   IIBSpin.upper_smul,IIBSpin.upper_smul,IIBSpin.upper_one]
 fin_cases i <;> rfl

lemma step_eigen(a b:ℝ)(i:Fin 3)(s t:Bool):
 step a b i *ᵥ basis s t=((a:ℂ)+(b:ℂ)*Complex.I*weights s t i) • basis s t:=by
 unfold step
 rw [Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,weight_eigen]
 module

theorem actual_eigen{a b:ℝ}(hu:a^2+b^2=1)(s t:Bool):
 combined a b *ᵥ basis s t=(if s=true∧t=true then hphase a b^4 else 1) • basis s t:=by
 rw [combined,Matrix.smul_mulVec,←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec]
 simp only [step_eigen,Matrix.mulVec_smul,smul_smul]
 have H:=unit_pair hu
 have H2:hphase a b^2*hbar a b^2=1:=by
  rw [←mul_pow,H,one_pow]
 apply congrArg (fun z:ℂ=>z • basis s t)
 cases s <;> cases t <;>
  simp [weights,eSign,hphase,hbar] at H2 ⊢ <;>
  first | (ring_nf; done) | linear_combination H2

def eigenPhase(a b:ℝ)(s t:Bool):ℂ:=if s=true∧t=true then hphase a b^4 else 1

theorem exact_triplet{a b:ℝ}(hu:a^2+b^2=1)(hn:hphase a b^4≠1)(v:V4):
 combined a b *ᵥ v=v↔coef v true true=0:=by
 have H:∀s t,combined a b *ᵥ basis s t=eigenPhase a b s t • basis s t:=actual_eigen hu
 constructor
 · intro E
   have J:=coefficient_action (combined a b) (eigenPhase a b) H v true true
   rw [E] at J
   have Z:coef v true true*(hphase a b^4-1)=0:=by unfold eigenPhase at J;simp at J;linear_combination -J
   exact (mul_eq_zero.mp Z).resolve_right (sub_ne_zero.mpr hn)
 · intro E
   rw [eig_expansion _ _ H]
   have J:=basis_complete v
   simp_rw [bool_sum] at J ⊢
   simp [E,eigenPhase] at J ⊢
   exact J

#print axioms step_phys
#print axioms exact_triplet
end AdS5CFT4.SUSY.SFold
