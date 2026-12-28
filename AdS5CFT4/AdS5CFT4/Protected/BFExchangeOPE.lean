import AdS5CFT4.Protected.BFExchangeMellinPole
import AdS5CFT4.Protected.BFCriticalDictionary
import AdS5CFT4.Protected.StressTensorOPE

/-! # Residue of the normalized exchanged scalar equals its true cubic OPE squared
The unit kinetic BF two-point flux is q=1/(2π²) in the positive logarithmic
source convention. The three-point coefficient is read from a real finite
Witten integral at three separated positions, not analytic continuation. At
cubic coupling g this fixes the normalized pole residue g²/(32π²). Matching
to a separately measured finite-colour Wick C₂₂₂² gives g²=256π²/dim(g)
*if* that reduced protected coefficient is identified across the two theories.
No ten-dimensional cubic coupling, all exchange fields, or full duality follows. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.BFExchange
open Real MeasureTheory Set Filter Contact Four StressWick
open scoped Topology
def cube (g:ℝ) (a b c:E4) (P:Point 4) :=
  g*P.1^(-(5:ℝ))*BF.propagator P.1 (dist P.2 a^2)*BF.propagator P.1 (dist P.2 b^2)*BF.propagator P.1 (dist P.2 c^2)

def measuredCubic (g:ℝ):=g*BF.normC^3*(π^2/2)
lemma bf_leg (P:Point 4) (a:E4) : BF.propagator P.1 (dist P.2 a^2)=BF.normC*Kraw 2 P.1 P.2 a := by
  unfold BF.propagator BF.normC Kraw;rw [rpow_two,div_pow,add_comm (P.1^2),inv_pow];ring

theorem true_cubic (g:ℝ) {a b c:E4} (h₁:a≠b) (h₂:b≠c) (h₃:a≠c) :
    (∫ P,cube g a b c P ∂halfSpace 4)=
    measuredCubic g/(dist a b^2*dist b c^2*dist a c^2) := by
  have eq (P:Point 4):cube g a b c P=(g*BF.normC^3)*fullDensity dim222 a b c P := by
    unfold cube fullDensity;simp_rw [bf_leg];norm_num [dim222,Data.a,Data.b,Data.c];ring
  simp_rw [eq];rw [integral_const_mul];change _*fullIntegral dim222 a b c=_
  rw [contact_three dim222 h₁ h₂ h₃]
  norm_num [dim222,contactCoefficient,Data.a,Data.b,Data.c,Data.u,Real.Gamma_nat_eq_factorial,
    Real.rpow_neg_eq_inv_rpow,measuredCubic,div_eq_mul_inv,mul_inv_rev,inv_pow];ring

def unitCubic (g:ℝ):=measuredCubic g/(sqrt BF.normC)^3
def unitExchangePole (g s:ℝ):=(g^2*BF.normC^4/BF.normC^2)*barePole s

theorem unitCubic_sq (g:ℝ) : (unitCubic g)^2=g^2/(32*π^2) := by
  have Q:0<BF.normC:=by unfold BF.normC;positivity
  rw [unitCubic,div_pow,←pow_mul,show 3*2=2*3 by decide,pow_mul,sq_sqrt Q.le]
  unfold measuredCubic BF.normC;field_simp [pi_ne_zero] <;> ring

theorem actual_residue_ope (g:ℝ) :
    Tendsto (fun s=>(s-1)*unitExchangePole g s) (𝓝[>] (1:ℝ)) (𝓝 ((unitCubic g)^2)) := by
  have eq (s:ℝ):(s-1)*unitExchangePole g s=(g^2*BF.normC^4/BF.normC^2)*((s-1)*barePole s) := by unfold unitExchangePole;ring
  simp_rw [eq];rw [unitCubic_sq]
  have e:(g^2*BF.normC^4/BF.normC^2)*(π^2/8)=g^2/(32*π^2):=by
    unfold BF.normC;field_simp [pi_ne_zero] <;> ring
  simpa only [←e] using residue.const_mul (g^2*BF.normC^4/BF.normC^2)

theorem finite_colour_calibration {n:ℕ} (hn:0<n) (g:ℝ) :
    (unitCubic g)^2=(measuredOPE n)^2 ↔ g^2=256*π^2/n := by
  rw [unitCubic_sq,measuredOPE_sq hn]
  have h:(n:ℝ)≠0:=by exact_mod_cast hn.ne'
  field_simp [pi_ne_zero,h] <;> constructor <;> intro H <;> linarith only [H]

end AdS5CFT4.Protected.Witten.BFExchange
#print axioms AdS5CFT4.Protected.Witten.BFExchange.actual_residue_ope
#print axioms AdS5CFT4.Protected.Witten.BFExchange.finite_colour_calibration
