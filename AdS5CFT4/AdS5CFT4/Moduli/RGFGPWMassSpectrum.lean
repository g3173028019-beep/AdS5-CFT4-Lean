import AdS5CFT4.Moduli.RGFGPWHessian
/-! Actual canonical scalar masses at the two FGPW endpoints.
The IR pair has m²L_IR²=4±2√7 and standard dimensions
3+√7, 1+√7. This is the two-active-mode truncation only,
not the entire Kaluza–Klein or interacting CFT spectrum. -/
noncomputable section
namespace AdS5CFT4.Moduli.RGWall.FGPW
open Real Matrix
abbrev M2:=Matrix (Fin 2) (Fin 2) ℝ
theorem UV_H {L:ℝ}(lp:0<L):L•H L 0 0=(!![-2,0;0,-1]:M2):=by
  ext i j;fin_cases i <;>fin_cases j <;>simp [H,Uxx,Uxy,Uyy,R,smul_eq_mul] <;>field_simp [lp.ne'] <;>ring
theorem IR_H {L:ℝ}(lp:0<L):LIR L•H L xIR yIR=(!![-2,sqrt 6;sqrt 6,0]:M2):=by
  have pos:=Rpos xIR
  have sq:(sqrt (6:ℝ))^2=6:=by norm_num
  have sp:0<sqrt (6:ℝ):=by positivity
  have e:R xIR^2=2/R xIR:=by field_simp [pos.ne'];exact RIR_cube
  ext i j;fin_cases i <;>fin_cases j <;>simp [H,Uxx,Uxy,Uyy,LIR,smul_eq_mul,coshIR,sinhIR,e]
  all_goals field_simp [lp.ne',pos.ne',sp.ne'] <;>ring_nf
  all_goals try rw [sq] <;>ring
theorem scaled_mass_pattern {L x y l:ℝ}(lp:0<L)(xz:Ux L x y=0)(yz:Uy L x y=0)(normal:l*U L x y= -6):
    l^2•actualMass L x y=(l•H L x y)*(l•H L x y)+(4:ℝ)•(l•H L x y):=by
  rw [actual_mass_at lp xz yz]
  ext i j;fin_cases i <;>fin_cases j <;>simp [Matrix.mul_apply,H,Fin.sum_univ_two,smul_eq_mul]
  all_goals try ring_nf
  all_goals first | linear_combination -(2/3)*l*Uxx L x y*normal | linear_combination -(2/3)*l*Uxy L x y*normal | linear_combination -(2/3)*l*Uyy L x y*normal
theorem normal_UV {L:ℝ}(lp:0<L):L*U L 0 0= -6:=by rw [(UV lp).1];field_simp [lp.ne']
theorem normal_IR {L:ℝ}(lp:0<L):LIR L*U L xIR yIR= -6:=by
  rw [(IR lp).1];unfold LIR;field_simp [lp.ne',(Rpos xIR).ne'] <;>ring
theorem actual_UV_mass {L:ℝ}(lp:0<L):L^2•actualMass L 0 0=(!![-4,0;0,-3]:M2):=by
  rw [scaled_mass_pattern lp (UV lp).2.1 (UV lp).2.2 (normal_UV lp),UV_H lp]
  ext i j;fin_cases i <;>fin_cases j <;>norm_num [Matrix.mul_apply,Fin.sum_univ_two,smul_eq_mul]
theorem actual_IR_mass {L:ℝ}(lp:0<L):
    (LIR L)^2•actualMass L xIR yIR=(!![2,2*sqrt 6;2*sqrt 6,6]:M2):=by
  rw [scaled_mass_pattern lp (IR lp).2.1 (IR lp).2.2 (normal_IR lp),IR_H lp]
  ext i j;fin_cases i <;>fin_cases j <;>norm_num [Matrix.mul_apply,Fin.sum_univ_two,smul_eq_mul]
  all_goals ring_nf
  all_goals norm_num
def mode(k:ℝ):Fin 2→ℝ:=![k-1,sqrt 6]
theorem true_IR_eigen {L k:ℝ}(lp:0<L)(kk:k^2=7):
    ((LIR L)^2•actualMass L xIR yIR)*ᵥmode k=(4+2*k)•mode k ∧ mode k≠0:=by
  rw [actual_IR_mass lp]
  have ss:(sqrt (6:ℝ))^2=6:=by norm_num
  constructor
  · ext i;fin_cases i <;>simp [Matrix.mulVec, dotProduct,Fin.sum_univ_two,mode,smul_eq_mul]
    · ring_nf;rw [kk,ss];ring
    · ring
  · intro e
    have q:=congrFun e 1
    simp [mode] at q
theorem dimensions_at_IR {Δ:ℝ}(s:Bool):
    Δ≥2 ∧ Δ*(Δ-4)=4+(if s then 2*sqrt 7 else -2*sqrt 7) ↔
      Δ=if s then 3+sqrt 7 else 1+sqrt 7:=by
  have p:1<sqrt (7:ℝ):=(lt_sqrt (by norm_num)).mpr (by norm_num)
  have sq:(sqrt (7:ℝ))^2=7:=by norm_num
  cases s <;>simp
  · constructor
    · rintro ⟨d,h⟩
      have e:(Δ-(1+sqrt 7))*(Δ-(3-sqrt 7))=0:=by linear_combination h-sq
      rcases mul_eq_zero.mp e with a|b <;>linarith
    · rintro rfl;constructor
      · linarith
      · nlinarith only [sq]
  · constructor
    · rintro ⟨d,h⟩
      have e:(Δ-(3+sqrt 7))*(Δ-(1-sqrt 7))=0:=by linear_combination h-sq
      rcases mul_eq_zero.mp e with a|b <;>linarith
    · rintro rfl;constructor
      · linarith
      · nlinarith only [sq]
#print axioms actual_UV_mass
#print axioms actual_IR_mass
#print axioms true_IR_eigen
#print axioms dimensions_at_IR
end AdS5CFT4.Moduli.RGWall.FGPW
