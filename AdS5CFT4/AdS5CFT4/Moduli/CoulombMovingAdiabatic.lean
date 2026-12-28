import AdS5CFT4.Moduli.CoulombMovingOscillator
/-! Sharp classical frequency-variation diagnostic of the actual
moving spectator W oscillator. No use of a quantum adiabatic
criterion, scattering solution, or production probability. The
fixed-real-phase mode also satisfies the true scalar Gauss matrix. -/
noncomputable section
namespace AdS5CFT4.Moduli.MovingSpectator
open Real Matrix Finset Set
open scoped Matrix BigOperators ComplexConjugate

def frequency(b u t:ℝ):ℝ:=sqrt (b^2+u^2*t^2)
def rate(b u t:ℝ):ℝ:=u^2*t/frequency b u t
def diagnostic(b u t:ℝ):ℝ:=|rate b u t|/(frequency b u t)^2
def cap(b u:ℝ):ℝ:=2*|u|/(3*sqrt 3*b^2)

theorem frequency_pos {b:ℝ}(bp:0<b)(u t:ℝ):0<frequency b u t:=by unfold frequency;positivity

theorem frequency_jet {b:ℝ}(bp:0<b)(u t:ℝ):HasDerivAt (frequency b u) (rate b u t) t:=by
  have D:HasDerivAt (fun s:ℝ=>b^2+u^2*s^2) (2*u^2*t) t:=by
    apply (((hasDerivAt_pow 2 t).const_mul (u^2)).const_add (b^2)).congr_deriv
    ring
  apply (D.sqrt (by positivity : b^2+u^2*t^2≠0)).congr_deriv
  unfold rate frequency;ring

theorem diagnostic_square {b:ℝ}(bp:0<b)(u t:ℝ):
    diagnostic b u t^2=u^4*t^2/(b^2+u^2*t^2)^3:=by
  have P:=frequency_pos bp u t
  have E:(frequency b u t)^2=b^2+u^2*t^2:=Real.sq_sqrt (by positivity)
  unfold diagnostic rate
  rw [div_pow,sq_abs,div_pow,mul_pow,←pow_mul,E]
  rw [show b^2+u^2*t^2=(frequency b u t)^2 from E.symm]
  field_simp [P.ne'];ring

theorem cap_square {b:ℝ}(bp:0<b)(u:ℝ):cap b u^2=4*u^2/(27*b^4):=by
  unfold cap
  rw [div_pow,mul_pow,mul_pow,mul_pow,sq_abs,sq_sqrt (by norm_num:0≤(3:ℝ)),←pow_mul]
  norm_num <;>ring

theorem exact_gap(b u t:ℝ):
    4*u^2*(b^2+u^2*t^2)^3-(u^4*t^2)*(27*b^4)=
      u^2*(2*u^2*t^2-b^2)^2*(u^2*t^2+4*b^2):=by ring

theorem diagnostic_le {b:ℝ}(bp:0<b)(u t:ℝ):diagnostic b u t≤cap b u:=by
  apply (sq_le_sq₀ (by unfold diagnostic;positivity) (by unfold cap;positivity)).mp
  rw [diagnostic_square bp,cap_square bp]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  rw [←sub_nonneg,exact_gap]
  positivity

theorem cap_attained {b u:ℝ}(bp:0<b)(hu:u≠0):
    diagnostic b u (b/(sqrt 2*|u|))=cap b u:=by
  let t:=b/(sqrt 2*|u|)
  have A:0 < |u|:=abs_pos.mpr hu
  have D:u^2*t^2=b^2/2:=by
    unfold t
    rw [div_pow,mul_pow,sq_sqrt (by norm_num:0≤(2:ℝ)),sq_abs]
    field_simp [hu]
  change diagnostic b u t=cap b u
  apply (sq_eq_sq₀ (by unfold diagnostic;positivity) (by unfold cap;positivity)).mp
  rw [diagnostic_square bp,cap_square bp]
  apply (div_eq_div_iff (by positivity) (by positivity)).mpr
  have E:=exact_gap b u t
  have Z:2*u^2*t^2-b^2=0:=by nlinarith only [D]
  rw [Z,zero_pow (by decide:2≠0),mul_zero,zero_mul] at E
  linarith

theorem diagnostic_maximum {b u:ℝ}(bp:0<b)(hu:u≠0):IsGreatest (Set.range (diagnostic b u)) (cap b u):=
  ⟨⟨b/(sqrt 2*|u|),cap_attained bp hu⟩,fun e ⟨t,h⟩=>h ▸ diagnostic_le bp u t⟩

theorem real_spectator_gauss(b u t w wd:ℝ):
    (∑I,bracket (sampleFields b u t (w:ℂ) I) (sampleVelocity u (wd:ℂ) I))=0:=by
  apply sum_eq_zero
  intro I _
  by_cases h:I=2
  · subst I
    have E:diagonalScalars (position b u t) 2=0:=by ext a c;fin_cases a <;>fin_cases c <;>simp [diagonalScalars,position]
    have F:diagonalScalars (velPosition u) 2=0:=by ext a c;fin_cases a <;>fin_cases c <;>simp [diagonalScalars,velPosition,position]
    simp only [sampleFields,shiftedScalars,sampleVelocity,spectator,ite_true,one_smul,E,F,zero_add]
    ext a c;fin_cases a <;>fin_cases c <;>simp [bracket,rootPair,Matrix.mul_apply,Fin.sum_univ_two] <;>ring
  · simp only [sampleFields,shiftedScalars,sampleVelocity,spectator,h,ite_false,smul_zero,add_zero]
    exact sub_eq_zero.mpr (Matrix.commute_diagonal _ _).eq

#print axioms frequency_jet
#print axioms diagnostic_maximum
#print axioms real_spectator_gauss
end AdS5CFT4.Moduli.MovingSpectator
