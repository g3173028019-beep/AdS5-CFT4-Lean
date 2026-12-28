import AdS5CFT4.Perturbative.HarmonicCutFullFlavor
import AdS5CFT4.Perturbative.NarainLaurentResidue

/-! Actual timelike two-body cut in the rest frame.
The scalar minimal tree form factor and color-ordered MHV
supercut are physical inputs of Wilhelm 1410.6309v3
Appendix B (B.1)-(B.7); use the previously checked exterior
supercharge/Berezin factors, but measure the actual spinor
kinematics and azimuth-dependent components independently. -/
noncomputable section
namespace AdS5CFT4.Perturbative.MinimalFF
open Complex Matrix
open AdS5CFT4.SUSY AdS5CFT4.SUSY.Ward
open AdS5CFT4.Perturbative.HarmonicCut.MHV (bracket)
open scoped ComplexConjugate

def phase(φ:ℝ):ℂ:=cexp (I*(φ:ℂ))
theorem phase_conj(φ:ℝ):conj (phase φ)=phase (-φ):=by
  unfold phase
  rw [←Complex.exp_conj]
  simp [Complex.conj_I]
theorem phase_unit(φ:ℝ):phase φ*conj (phase φ)=1:=by
  rw [phase_conj]
  unfold phase
  rw [←Complex.exp_add]
  simp
theorem phase_ne(φ:ℝ):phase φ≠0:=Complex.exp_ne_zero _

def p1(r:ℝ):Weyl:=![(r:ℂ),0]
def p2(r:ℝ):Weyl:=![0,(r:ℂ)]
def l1(r θ φ:ℝ):Weyl:=![(r:ℂ)*Real.cos θ,(r:ℂ)*Real.sin θ*phase φ]
def l2(r θ φ:ℝ):Weyl:=![-(r:ℂ)*Real.sin θ*conj (phase φ),(r:ℂ)*Real.cos θ]

def nullMomentum(v:Weyl):Matrix (Fin 2) (Fin 2) ℂ:=fun i j=>v i*conj (v j)

theorem actual_null(v:Weyl):(nullMomentum v).det=0:=by
  simp [nullMomentum,Matrix.det_fin_two];ring

theorem real_sincos(θ:ℝ):(Real.sin θ:ℂ)^2+(Real.cos θ:ℂ)^2=1:=by
  exact_mod_cast Real.sin_sq_add_cos_sq θ

theorem momentum_conserved(r θ φ:ℝ):
    nullMomentum (l1 r θ φ)+nullMomentum (l2 r θ φ)=
      nullMomentum (p1 r)+nullMomentum (p2 r):=by
  apply Matrix.ext
  intro i j
  fin_cases i <;>fin_cases j <;>
  simp [nullMomentum,p1,p2,l1,l2,map_mul,map_neg,Complex.conj_ofReal,Complex.conj_conj]
  all_goals simp only [←Complex.ofReal_cos,←Complex.ofReal_sin,Complex.conj_ofReal]
  all_goals try ring
  all_goals have S:=real_sincos θ
  all_goals have P:=phase_unit φ
  all_goals linear_combination (r:ℂ)^2*S+((r:ℂ)^2*(Real.sin θ:ℂ)^2)*P

theorem invariant_s(r:ℝ):(nullMomentum (p1 r)+nullMomentum (p2 r)).det=(r:ℂ)^4:=by
  simp [Matrix.det_fin_two,nullMomentum,p1,p2,Complex.conj_ofReal]
  ring

theorem invariant_t(r θ φ:ℝ):
    (nullMomentum (p1 r)-nullMomentum (l1 r θ φ)).det= -(r:ℂ)^4*(Real.sin θ:ℂ)^2:=by
  simp [Matrix.det_fin_two,nullMomentum,p1,l1,map_mul,Complex.conj_ofReal]
  have P:=phase_unit φ
  have S:=real_sincos θ
  simp only [←Complex.ofReal_cos,←Complex.ofReal_sin,Complex.conj_ofReal]
  linear_combination -((r:ℂ)^4*(Real.sin θ:ℂ)^2)*P

theorem physical_brackets(r θ φ:ℝ):
    bracket (p1 r) (p2 r)=(r:ℂ)^2 ∧
    bracket (l1 r θ φ) (l2 r θ φ)=(r:ℂ)^2 ∧
    bracket (p1 r) (l1 r θ φ)=(r:ℂ)^2*Real.sin θ*phase φ ∧
    bracket (p2 r) (l2 r θ φ)=(r:ℂ)^2*Real.sin θ*conj (phase φ) ∧
    bracket (p1 r) (l2 r θ φ)=(r:ℂ)^2*Real.cos θ ∧
    bracket (p2 r) (l1 r θ φ)= -(r:ℂ)^2*Real.cos θ:=by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals simp [bracket,p1,p2,l1,l2]
  all_goals try simp only [←Complex.ofReal_cos,←Complex.ofReal_sin]
  all_goals try ring
  all_goals have S:=real_sincos θ
  all_goals have P:=phase_unit φ
  all_goals linear_combination (r:ℂ)^2*S+((r:ℂ)^2*(Real.sin θ:ℂ)^2)*P

def sameFlavor(r θ φ:ℝ):ℂ:=
  bracket (p1 r) (p2 r)*bracket (l1 r θ φ) (l2 r θ φ)/
    (bracket (p1 r) (l1 r θ φ)*bracket (p2 r) (l2 r θ φ))
def directFlavor(r θ φ:ℝ):ℂ:=
  -(bracket (p1 r) (l2 r θ φ)*bracket (p2 r) (l1 r θ φ))/
    (bracket (p1 r) (l1 r θ φ)*bracket (p2 r) (l2 r θ φ))

theorem actual_scalar_cut(r θ φ:ℝ)(hr:r≠0)(ht:Real.sin θ≠0):
    sameFlavor r θ φ=1/(Real.sin θ:ℂ)^2 ∧
      directFlavor r θ φ=(Real.cos θ:ℂ)^2/(Real.sin θ:ℂ)^2:=by
  obtain ⟨A,B,C,D,E,F⟩:=physical_brackets r θ φ
  unfold sameFlavor directFlavor
  rw [A,B,C,D,E,F]
  have N:(r:ℂ)≠0:=by exact_mod_cast hr
  have T:(Real.sin θ:ℂ)≠0:=by exact_mod_cast ht
  have P:phase φ*conj (phase φ)=1:=phase_unit φ
  have H: (r:ℂ)^2*Real.sin θ*phase φ*((r:ℂ)^2*Real.sin θ*conj (phase φ))=
      (r:ℂ)^4*(Real.sin θ:ℂ)^2:=by
    calc
      _=(r:ℂ)^4*(Real.sin θ:ℂ)^2*(phase φ*conj (phase φ)):=by ring
      _=_:=by rw [P,mul_one]
  rw [H]
  constructor <;>field_simp [N,T] <;>ring

theorem true_IR_triangle(r θ φ:ℝ)(hr:r≠0)(ht:Real.sin θ≠0):
    sameFlavor r θ φ=
      - (nullMomentum (p1 r)+nullMomentum (p2 r)).det/
        (nullMomentum (p1 r)-nullMomentum (l1 r θ φ)).det:=by
  rw [(actual_scalar_cut r θ φ hr ht).1,invariant_s,invariant_t]
  field_simp [show (r:ℂ)≠0 by exact_mod_cast hr,
    show (Real.sin θ:ℂ)≠0 by exact_mod_cast ht]

theorem actual_direct_subtraction(r θ φ:ℝ)(hr:r≠0)(ht:Real.sin θ≠0):
    directFlavor r θ φ-sameFlavor r θ φ= -1:=by
  rw [(actual_scalar_cut r θ φ hr ht).1,(actual_scalar_cut r θ φ hr ht).2]
  have S:=real_sincos θ
  field_simp [show (Real.sin θ:ℂ)≠0 by exact_mod_cast ht]
  linear_combination S

theorem actual_fermionic_ratios(r θ φ:ℝ)(hr:r≠0)(ht:Real.sin θ≠0):
    bracket (p1 r) (l2 r θ φ)/bracket (p2 r) (l2 r θ φ)=
      (Real.cos θ:ℂ)/(Real.sin θ:ℂ)*phase φ ∧
    bracket (p2 r) (l1 r θ φ)/bracket (p1 r) (l1 r θ φ)=
      -(Real.cos θ:ℂ)/(Real.sin θ:ℂ)*conj (phase φ):=by
  obtain ⟨A,B,C,D,E,F⟩:=physical_brackets r θ φ
  rw [C,D,E,F]
  have N:(r:ℂ)≠0:=by exact_mod_cast hr
  have T:(Real.sin θ:ℂ)≠0:=by exact_mod_cast ht
  have W:=phase_unit φ
  have W1:conj (phase φ)≠0:=by intro H;rw [H,mul_zero] at W;norm_num at W
  constructor
  · field_simp [N,T,W1]
    linear_combination -(Real.cos θ:ℂ)*W
  · field_simp [N,T,phase_ne φ]
    linear_combination (Real.cos θ:ℂ)*W

#print axioms momentum_conserved
#print axioms true_IR_triangle
#print axioms actual_direct_subtraction
#print axioms actual_fermionic_ratios
end AdS5CFT4.Perturbative.MinimalFF
