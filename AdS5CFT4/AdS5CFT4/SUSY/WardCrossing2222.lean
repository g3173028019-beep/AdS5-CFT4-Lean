import AdS5CFT4.Protected.StressTensorTwistedWard

/-! # The physical 1↔3 crossing of the complete 2222 Ward ansatz
The spacetime and internal cross-ratios transform differently. The actual
Gaussian four-point reference is crossing symmetric; after subtracting that
reference, the Ward remainder obeys a homogeneous equation. This does not
give the subtracted, interaction-dependent remainder positive coefficients. -/
noncomputable section
namespace AdS5CFT4.SUSY.StressCross
open AdS5CFT4.Protected
def u (z w:ℂ) := z*w
def v (z w:ℂ) := (1-z)*(1-w)
def tau (a b:ℂ) := (1-a)*(1-b)
def turn (a:ℂ) := a/(a-1)
def crossWeight (z w a b:ℂ) := u z w*tau a b/v z w
def gap (H:ℂ→ℂ→ℂ) (z w:ℂ) := (v z w)^2*H z w-(u z w)^2*H (1-z) (1-w)
abbrev Four:=ℂ→ℂ→ℂ→ℂ→ℂ
def defect (S:Four) (z w a b:ℂ) := (v z w)^2*(S z w a b-
  (crossWeight z w a b)^2*S (1-z) (1-w) (turn a) (turn b))
def dressed (S:Four) (H:ℂ→ℂ→ℂ) (z w a b:ℂ) := S z w a b+Ward2222.pref z w a b*H z w
def gaussian (invC z w a b:ℂ) :=
  StressWick.free invC (u z w*(a*b)) (crossWeight z w a b)

theorem turn_factor (z a:ℂ) (ha:a≠1) : (1-a)*(1-(1-z)*turn a)=1-z*a := by
  unfold turn; field_simp [sub_ne_zero.mpr ha]; ring

theorem turn_pref {a b:ℂ} (ha:a≠1) (hb:b≠1) (z w:ℂ) :
    (tau a b)^2*Ward2222.pref (1-z) (1-w) (turn a) (turn b)=Ward2222.pref z w a b := by
  have f:=turn_factor z a ha; have g:=turn_factor w a ha
  have h:=turn_factor z b hb; have j:=turn_factor w b hb
  rw [Ward2222.pref,Ward2222.pref,← f,← g,← h,← j]; unfold tau; ring

private theorem y_scale {z w a b:ℂ} (V:v z w≠0) :
    (v z w)^2*crossWeight z w a b^2=(u z w)^2*(tau a b)^2 := by
  unfold crossWeight; field_simp [V]

theorem separate_defect (S:Four) (H:ℂ→ℂ→ℂ) {z w a b:ℂ} (V:v z w≠0) (ha:a≠1) (hb:b≠1) :
    defect (dressed S H) z w a b=defect S z w a b+Ward2222.pref z w a b*gap H z w := by
  have sc:=y_scale (a:=a) (b:=b) V
  have pf:=turn_pref ha hb z w
  unfold defect dressed gap
  linear_combination -(Ward2222.pref (1-z) (1-w) (turn a) (turn b)*H (1-z) (1-w))*sc-
    ((u z w)^2*H (1-z) (1-w))*pf

theorem gaussian_cross (invC:ℂ) {z w a b:ℂ} (U:u z w≠0) (V:v z w≠0) (ha:a≠1) (hb:b≠1) :
    defect (gaussian invC) z w a b=0 := by
  let A:=u z w*(a*b); let Y:=crossWeight z w a b
  have ta : tau a b≠0 := mul_ne_zero (sub_ne_zero.mpr (Ne.symm ha)) (sub_ne_zero.mpr (Ne.symm hb))
  have yn : Y≠0 := div_ne_zero (mul_ne_zero U ta) V
  have ru : u (1-z) (1-w)=v z w := rfl
  have rv : v (1-z) (1-w)=u z w := by simp [u,v]
  have tx : (turn a)*(turn b)=a*b/(tau a b) := by
    unfold turn tau; field_simp [sub_ne_zero.mpr ha,sub_ne_zero.mpr hb,sub_ne_zero.mpr (Ne.symm ha),sub_ne_zero.mpr (Ne.symm hb)] <;> ring
  have ty : tau (turn a) (turn b)=1/(tau a b) := by
    unfold tau turn; field_simp [sub_ne_zero.mpr ha,sub_ne_zero.mpr hb,sub_ne_zero.mpr (Ne.symm ha),sub_ne_zero.mpr (Ne.symm hb)] <;> ring
  have sx : u (1-z) (1-w)*(turn a*turn b)=A/Y := by
    rw [ru,tx]; dsimp [A,Y,crossWeight]; field_simp [U,V,ta]
  have sy : crossWeight (1-z) (1-w) (turn a) (turn b)=1/Y := by
    unfold crossWeight; rw [ru,rv,ty]; dsimp [Y,crossWeight]; field_simp [U,V,ta]
  unfold defect gaussian; rw [sx,sy]
  change (v z w)^2*(StressWick.free invC A Y-Y^2*StressWick.free invC (A/Y) (1/Y))=0
  unfold StressWick.free; field_simp [yn]; ring

theorem candidate_eq_dressed (H:ℂ→ℂ→ℂ) (invC:ℂ) :
    Ward2222.candidate H invC=dressed (gaussian invC) H := by
  funext z w a b
  unfold Ward2222.candidate dressed gaussian crossWeight u v tau
  rw [div_mul_eq_mul_div]

theorem candidate_cross_iff (H:ℂ→ℂ→ℂ) (invC:ℂ) {z w:ℂ} (U:u z w≠0) (V:v z w≠0) :
    (∀a b:ℂ,a≠1 → b≠1 → defect (Ward2222.candidate H invC) z w a b=0) ↔ gap H z w=0 := by
  have e (a b:ℂ) (ha:a≠1) (hb:b≠1) : defect (Ward2222.candidate H invC) z w a b=
      Ward2222.pref z w a b*gap H z w := by
    rw [candidate_eq_dressed]
    rw [separate_defect _ _ V ha hb,gaussian_cross invC U V ha hb,zero_add]
  constructor
  · intro all; have p:=all 0 0 zero_ne_one zero_ne_one
    rw [e _ _ zero_ne_one zero_ne_one] at p; simpa [Ward2222.pref] using p
  · intro h a b ha hb; rw [e _ _ ha hb,h,mul_zero]

#print axioms turn_pref
#print axioms gaussian_cross
#print axioms candidate_cross_iff
end AdS5CFT4.SUSY.StressCross
