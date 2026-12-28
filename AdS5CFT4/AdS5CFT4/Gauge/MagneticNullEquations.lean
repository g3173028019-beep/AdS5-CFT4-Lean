import AdS5CFT4.Gauge.MagneticNullPhysical
import AdS5CFT4.Gauge.MagneticNullMatter

/-! Exact original minimal Einstein–Maxwell–Chern–Simons equations in
the null electric ansatz. The physically normalized diagonal Cartan
has d*F+F∧F/√3=0 and trace-reversed half-Maxwell stress; this is the
previously verified equal-STU physical truncation. Sign of chirality
is fixed by the chosen coordinate orientation. -/
noncomputable section
namespace AdS5CFT4.Gauge.MagneticNull
open Real Matrix

def Einstein (Q:Fields) (L B E rho:ℝ) : Prop :=
  ∀i j:I,Ricci Q rho i j = -4/L^2*gfield Q rho i j+
    traceReversed (Q.p rho) (Q.w rho) (Q.h rho) E B i j

def BaseEq (L B W A V a b:ℝ):Prop:=
  -2*a-2*b-2*A^2-2*V^2 = -4/L^2-(B/W)^2/6 ∧
  EA A V a = 4/L^2+(B/W)^2/6 ∧
  EV A V b = 4/L^2-(B/W)^2/3

def NullEq (P A V d dd E:ℝ):Prop:=P*nullD A V d dd+E^2=0

theorem original_Einstein (Q:Fields) (L B E t:ℝ) :
    Einstein Q L B E t ↔
      BaseEq L B (Q.w t) (Q.A t) (Q.V t) (Q.a t) (Q.b t) ∧
      NullEq (Q.p t) (Q.A t) (Q.V t) (Q.d t) (Q.dd t) E := by
  have hp:Q.p t≠0:=(Q.hp t).ne'
  have hw:Q.w t≠0:=(Q.hw t).ne'
  constructor
  · intro H
    have hr:=H r r
    have hu:=H u u
    have huv:=H u v
    have hx:=H x x
    unfold r at hr
    unfold u at hu huv
    unfold v at huv
    unfold x at hx
    rw [actual_Ricci,actual_radial,true_stress_split] at hr
    rw [actual_Ricci,actual_slice,true_stress_split] at hu huv hx
    simp [gfield,metric5,expectedStress,r,u,v,x,y,q,lorentz,ricSlice] at hr hu huv hx
    have A0:EA (Q.A t) (Q.V t) (Q.a t)=4/L^2+(B/Q.w t)^2/6:=by
      exact (mul_left_cancel₀ hp (by linear_combination -huv))
    have V0:EV (Q.A t) (Q.V t) (Q.b t)=4/L^2-(B/Q.w t)^2/3:=by
      apply mul_left_cancel₀ hw
      have E0:(Q.w t)*(B/Q.w t)^2=B^2/Q.w t:=by field_simp [hw]
      rw [←E0] at hx
      linear_combination -hx
    refine ⟨⟨by linarith,A0,V0⟩,?_⟩
    unfold NullEq
    rw [A0] at hu
    linear_combination -2*hu
  · rintro ⟨⟨hr,ha,hv⟩,hn⟩ i j
    rw [actual_Ricci,true_stress_split]
    rcases i with i|i <;>rcases j with j|j
    · cases i;cases j
      rw [actual_radial]
      simp [gfield,metric5,expectedStress,r,u,v,x,y]
      linarith
    · cases i
      rw [(actual_mixed_ricci _ _ _ _ _ _ _ _ _ j).1]
      rcases j with j|j <;>fin_cases j <;>simp [gfield,metric5,expectedStress,r,u,v,x,y]
    · cases j
      rw [(actual_mixed_ricci _ _ _ _ _ _ _ _ _ i).2]
      rcases i with i|i <;>fin_cases i <;>simp [gfield,metric5,expectedStress,r,u,v,x,y]
    · rw [actual_slice]
      rcases i with i|i <;>rcases j with j|j <;>fin_cases i <;>fin_cases j <;>
        norm_num [ricSlice,q,lorentz,gfield,metric5,expectedStress,r,u,v,x,y,ha,hv] <;>
        try ring
      all_goals first | (unfold NullEq at hn; nlinarith) | (field_simp [hw]; ring)

def Maxwell (Q:Fields) (B:ℝ) (E:ℝ→ℝ) (t:ℝ):Prop:=
  deriv (fun rho=>starElectric (Q.p rho) (Q.w rho) (Q.h rho) (E rho) B) t+
    (1/sqrt 3)*wedge (E t) B=0

theorem original_Maxwell (Q:Fields) (B:ℝ) (E:ℝ→ℝ) (t:ℝ) :
    Maxwell Q B E t ↔ deriv (fun rho=>Q.w rho*E rho) t=2*B/sqrt 3*E t := by
  have H:(fun rho=>starElectric (Q.p rho) (Q.w rho) (Q.h rho) (E rho) B)=
    (fun rho=> -(Q.w rho*E rho)):=by
    funext rho
    rw [(actual_hodge (Q.hp rho) (Q.hw rho) (Q.h rho) (E rho) B).1]
    ring
  unfold Maxwell
  rw [H]
  change deriv (-(fun rho=>Q.w rho*E rho)) t + (1/sqrt 3)*wedge (E t) B=0 ↔ _
  rw [deriv.neg,actual_wedge]
  constructor <;>intro h
  · linear_combination -h
  · rw [h];ring

#print axioms original_Einstein
#print axioms original_Maxwell
end AdS5CFT4.Gauge.MagneticNull
