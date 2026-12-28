import Mathlib
noncomputable section
namespace AdS5CFT4.Moduli.CoulombDyonCritical
open Real Filter Set

def safe(θ t E B:ℝ):Prop:=∀p q:ℤ,p.natAbs.Coprime q.natAbs→
    (E*((p:ℝ)+θ*(q:ℝ))+B*(t*(q:ℝ)))^2≤((p:ℝ)+θ*(q:ℝ))^2+(t*(q:ℝ))^2
theorem charge_lagrange(E B x y:ℝ):(E*x+B*y)^2+(E*y-B*x)^2=(E^2+B^2)*(x^2+y^2):=by ring
theorem unit_safe {θ t E B:ℝ}(h:E^2+B^2≤1):safe θ t E B:=by
  intro p q _
  let x:ℝ:=(p:ℝ)+θ*(q:ℝ)
  let y:ℝ:=t*(q:ℝ)
  change (E*x+B*y)^2≤x^2+y^2
  nlinarith [charge_lagrange E B x y,mul_le_mul_of_nonneg_right h (show 0≤x^2+y^2 by positivity),sq_nonneg (E*y-B*x)]
lemma actual_rational_line {θ t E B:ℝ}(h:safe θ t E B)(r:ℚ):
    (E*((r:ℝ)+θ)+B*t)^2≤((r:ℝ)+θ)^2+t^2:=by
  have hp:r.num.natAbs.Coprime (Int.natAbs (r.den:ℤ)):=by simpa using r.reduced
  have H:=h r.num (r.den:ℤ) hp
  simp only [Int.cast_natCast] at H
  have hd:(r.den:ℝ)≠0:=by exact_mod_cast r.den_ne_zero
  rw [Rat.cast_def]
  calc
    _ = (E*((r.num:ℝ)+θ*(r.den:ℝ))+B*t*(r.den:ℝ))^2/(r.den:ℝ)^2:=by field_simp [hd] <;>ring
    _ ≤ (((r.num:ℝ)+θ*(r.den:ℝ))^2+(t*(r.den:ℝ))^2)/(r.den:ℝ)^2:=div_le_div_of_nonneg_right (by simpa [mul_assoc] using H) (sq_nonneg _)
    _ = _ :=by field_simp [hd] <;>ring
lemma actual_real_line {θ t E B:ℝ}(h:safe θ t E B)(x:ℝ):
    (E*(x+θ)+B*t)^2≤(x+θ)^2+t^2:=by
  refine Rat.denseRange_cast.induction_on x (isClosed_le (by fun_prop) (by fun_prop)) ?_
  intro r;exact actual_rational_line h r

theorem actual_full_charge_envelope {θ t E B:ℝ}(ht:0<t):safe θ t E B ↔ E^2+B^2≤1:=by
  refine ⟨?_,unit_safe⟩
  intro h
  by_cases hb:B=0
  · subst B
    have H:=h 1 0 (by decide)
    norm_num at H ⊢;nlinarith
  have hc: (E*(t*E/B)+B*t)^2≤(t*E/B)^2+t^2:=by
    simpa only [sub_add_cancel] using actual_real_line h (t*E/B-θ)
  have H:=mul_le_mul_of_nonneg_right hc (sq_nonneg B)
  have hh:t^2*(E^2+B^2)^2≤t^2*(E^2+B^2):=by
    calc
      _=(E*(t*E/B)+B*t)^2*B^2:=by field_simp [hb] <;>ring
      _≤((t*E/B)^2+t^2)*B^2:=H
      _=_:=by field_simp [hb] <;>ring
  have hh' := (mul_le_mul_iff_of_pos_left (sq_pos_of_pos ht)).mp hh
  by_contra! hc
  nlinarith [mul_pos (show 0<E^2+B^2 by linarith) (show 0<E^2+B^2-1 by linarith)]
theorem actual_supercritical {θ t E B:ℝ}(ht:0<t)(ho:1<E^2+B^2):
    ∃p q:ℤ,p.natAbs.Coprime q.natAbs ∧ ((p:ℝ)+θ*(q:ℝ))^2+(t*(q:ℝ))^2 < (E*((p:ℝ)+θ*(q:ℝ))+B*(t*(q:ℝ)))^2:=by
  have hs:¬safe θ t E B:=by rw [actual_full_charge_envelope ht];linarith
  by_contra! H
  apply hs;intro p q hp;exact H p q hp
theorem boundary_saturation {E B x y:ℝ}(hs:E^2+B^2=1):
    (E*x+B*y)^2=x^2+y^2 ↔ E*y=B*x:=by
  have h:=charge_lagrange E B x y
  rw [hs,one_mul] at h
  constructor <;> intro H
  · have z:(E*y-B*x)^2=0:=by linarith
    by_contra ne;exact (pow_ne_zero 2 (sub_ne_zero.mpr ne)) z
  · have z:E*y-B*x=0:=sub_eq_zero.mpr H;rw [z,zero_pow (by decide:2≠0),add_zero] at h;exact h
def BI(d b:ℝ):ℝ:=sqrt (1+d^2+b^2)
def Eforce(d b:ℝ):ℝ:=d/BI d b
def Hforce(d b:ℝ):ℝ:=b/BI d b
theorem actual_BI_forces(d b:ℝ):HasDerivAt (fun x=>BI x b) (Eforce d b) d ∧ HasDerivAt (BI d) (Hforce d b) b:=by
  have jD:HasDerivAt (fun x:ℝ=>1+x^2+b^2) (2*d) d:=by
    convert (((hasDerivAt_const d (1:ℝ)).add (hasDerivAt_pow 2 d)).add_const (b^2)) using 1 <;> first | rfl | ring
  have jB:HasDerivAt (fun x:ℝ=>1+d^2+x^2) (2*b) b:=by
    convert (hasDerivAt_const b (1+d^2)).add (hasDerivAt_pow 2 b) using 1 <;> first | rfl | ring
  constructor
  · apply (jD.sqrt (by positivity:1+d^2+b^2≠0)).congr_deriv;unfold Eforce BI;field_simp [show sqrt (1+d^2+b^2)≠0 by positivity] <;>ring
  · apply (jB.sqrt (by positivity:1+d^2+b^2≠0)).congr_deriv;unfold Hforce BI;field_simp [show sqrt (1+d^2+b^2)≠0 by positivity] <;>ring
theorem actual_finite_BI_interior(d b:ℝ): (Eforce d b)^2+(Hforce d b)^2<1:=by
  unfold Eforce Hforce BI
  rw [div_pow,div_pow,Real.sq_sqrt (by positivity)]
  rw [←add_div]
  exact (div_lt_one (by positivity)).2 (by linarith)
theorem actual_BI_all_dyons(θ t d b:ℝ):safe θ t (Eforce d b) (Hforce d b):=unit_safe (actual_finite_BI_interior d b).le
#print axioms actual_full_charge_envelope
#print axioms actual_supercritical
#print axioms actual_BI_forces
#print axioms actual_BI_all_dyons
end AdS5CFT4.Moduli.CoulombDyonCritical
