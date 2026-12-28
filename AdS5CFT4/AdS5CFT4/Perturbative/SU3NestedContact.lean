import AdS5CFT4.Perturbative.SU3WaveRead

/-! Physical two-flavor scattering in the holomorphic SU3
subsector: derive the matrix contact amplitude from the
actual exchange row, not by assigning a rational R matrix. -/
noncomputable section
namespace AdS5CFT4.Perturbative.SU3Chain
open Complex

def phase(u:ℝ):ℂ:=((u:ℂ)+I/2)/((u:ℂ)-I/2)
def rapidDiff(u v:ℝ):ℂ:=(u:ℂ)-(v:ℂ)

theorem phase_top_ne(u:ℝ):(u:ℂ)+I/2≠0:=by
  intro h
  have H:=congrArg Complex.im h
  norm_num [Complex.div_im,Complex.normSq_apply] at H

theorem phase_bottom_ne(u:ℝ):(u:ℂ)-I/2≠0:=by
  intro h
  have H:=congrArg Complex.im h
  norm_num [Complex.div_im,Complex.normSq_apply] at H

theorem phase_ne(u:ℝ):phase u≠0:=div_ne_zero (phase_top_ne u) (phase_bottom_ne u)

theorem rapidDiff_ne(u v:ℝ):rapidDiff u v+I≠0:=by
  intro h
  have H:=congrArg Complex.im h
  simp [rapidDiff] at H

theorem cross_generic (a b k:ℂ)(ha:a-k≠0)(hb:b-k≠0):
    (1+((a+k)/(a-k))*((b+k)/(b-k))-2*((a+k)/(a-k)))*(a-b-2*k)+
    (1+((a+k)/(a-k))*((b+k)/(b-k))-2*((b+k)/(b-k)))*(a-b+2*k)=0:=by
  field_simp [ha,hb]
  ring

theorem contact_cross(u v:ℝ):
    (1+phase u*phase v-2*phase u)*(rapidDiff u v-I) +
      (1+phase u*phase v-2*phase v)*(rapidDiff u v+I)=0:=by
  unfold phase rapidDiff
  have H:=cross_generic (u:ℂ) (v:ℂ) (I/2) (phase_bottom_ne u) (phase_bottom_ne v)
  rw [show 2*(I/2)=I by ring] at H
  exact H

def plusPhase(u v:ℝ):ℂ:=(rapidDiff u v-I)/(rapidDiff u v+I)

theorem contact_plus(u v:ℝ):
    (1+phase u*phase v-2*phase u)*plusPhase u v+
      (1+phase u*phase v-2*phase v)=0:=by
  unfold plusPhase
  apply (mul_right_cancel₀ (rapidDiff_ne u v))
  field_simp [rapidDiff_ne u v]
  linear_combination contact_cross u v

def nestedS(u v:ℝ)(A:Amp):Amp:=
  fun a b=>(rapidDiff u v*A b a-I*A a b)/(rapidDiff u v+I)

theorem nestedSym (u v:ℝ)(A:Amp)(a b:Flavor):
    nestedS u v A a b+nestedS u v A b a=
      plusPhase u v*(A a b+A b a):=by
  unfold nestedS plusPhase
  field_simp [rapidDiff_ne u v]
  ring

theorem nestedAnti (u v:ℝ)(A:Amp)(a b:Flavor):
    nestedS u v A a b-nestedS u v A b a= -(A a b-A b a):=by
  unfold nestedS
  field_simp [rapidDiff_ne u v]
  ring

theorem nested_sum (u v:ℝ)(A:Amp)(a b:Flavor):
    A a b+nestedS u v A a b=(1+plusPhase u v)/2*(A a b+A b a):=by
  have S:=nestedSym u v A a b
  have H:=nestedAnti u v A a b
  linear_combination (1/2:ℂ)*S+(1/2:ℂ)*H

theorem selected_contact(u v:ℝ)(A:Amp)(a b:Flavor):
    (1+phase u*phase v)*(A a b+nestedS u v A a b)
      -phase v*(A a b+A b a)-phase u*(nestedS u v A a b+nestedS u v A b a)=0:=by
  rw [nested_sum,nestedSym]
  linear_combination ((A a b+A b a)/2)*contact_plus u v

theorem genuine_chain_contact(u v:ℝ)(A:Amp)(l r:ℕ){a b:Flavor}
    (ha:a≠0)(hb:b≠0):
    closedRow (twoWord (l+1) 0 (r+1) a b)
      (waveRead (phase u) (phase v) A (nestedS u v A))=
    energy (phase u) (phase v) *
      waveRead (phase u) (phase v) A (nestedS u v A) (twoWord (l+1) 0 (r+1) a b):=by
  have H:=actual_chain_contact (phase u) (phase v) (phase_ne u) (phase_ne v)
    A (nestedS u v A) l r ha hb
  rw [selected_contact,mul_zero] at H
  exact sub_eq_zero.mp H

/-- The antisymmetric channel has phase −1. The symmetric channel
is the familiar XXX phase, now obtained jointly from the two
distinct-impurity exchange. -/
theorem channel_readout(u v:ℝ)(A:Amp)(a b:Flavor):
    (A b a=A a b→nestedS u v A a b=plusPhase u v*A a b) ∧
    (A b a= -A a b→nestedS u v A a b= -A a b):=by
  constructor
  · intro h
    unfold nestedS plusPhase
    rw [h]
    field_simp [rapidDiff_ne u v]
    <;>ring
  · intro h
    unfold nestedS
    rw [h]
    field_simp [rapidDiff_ne u v]
    <;>ring

#print axioms genuine_chain_contact
#print axioms channel_readout
end AdS5CFT4.Perturbative.SU3Chain
