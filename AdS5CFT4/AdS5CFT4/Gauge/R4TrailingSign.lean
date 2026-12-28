import AdS5CFT4.Gauge.R4TrailingReadout
/-! Sign of the specific leading classical corrected-background
drag ratio as a function of v. The zero is unique, not inferred
from several sample velocities. This does not imply a sign for
the full finite-λ observable including worldsheet loops. -/
noncomputable section
namespace AdS5CFT4.Gauge.R4Trailing
open Real Set
def polyCoeff(t:ℝ):ℝ:=15/2-45*t/16-2015*t^2/32+20*t^3
def polyD(t:ℝ):ℝ:= -45/16-2015*t/16+60*t^2
theorem actual_poly_jet(t:ℝ):HasDerivAt polyCoeff (polyD t) t:=by
  have H:=(((hasDerivAt_const t (15/2:ℝ)).sub
    (((hasDerivAt_id' t).const_mul 45).div_const 16)).sub
    (((hasDerivAt_pow 2 t).const_mul 2015).div_const 32)).add
    ((hasDerivAt_pow 3 t).const_mul 20)
  convert H using 1
  · funext x;unfold polyCoeff;simp only [Pi.sub_apply,Pi.add_apply]
  · unfold polyD;ring
theorem strictly_decreasing:StrictAntiOn polyCoeff (Icc (0:ℝ) 1):=by
  have C:Continuous polyCoeff:=by unfold polyCoeff;fun_prop
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) C.continuousOn
  intro t ht
  rw [interior_Icc] at ht
  rw [(actual_poly_jet t).deriv]
  unfold polyD
  nlinarith [mul_pos ht.1 (sub_pos.mpr ht.2)]
theorem unique_zero:
    ∃!q:ℝ,q∈Icc (0:ℝ) 1∧polyCoeff q=0:=by
  have C:Continuous polyCoeff:=by unfold polyCoeff;fun_prop
  have E:0≤polyCoeff 0:=by norm_num [polyCoeff]
  have F:polyCoeff 1≤0:=by norm_num [polyCoeff]
  obtain ⟨q,hq,Q⟩:=intermediate_value_Icc' zero_le_one C.continuousOn ⟨F,E⟩
  refine ⟨q,⟨hq,Q⟩,?_⟩
  intro r hr
  exact strictly_decreasing.injOn hr.1 hq (hr.2.trans Q.symm)
theorem unique_velocity_sign:
    ∃v0:ℝ,0<v0∧v0<1∧coefficient v0=0∧
      (65/100<v0^2∧v0^2<2/3)∧∀v:ℝ,0<v→v<1→
      (coefficient v<0 ↔ v<v0)∧
      (0<coefficient v ↔ v0<v)∧
      (coefficient v=0 ↔ v=v0):=by
  have C:Continuous polyCoeff:=by unfold polyCoeff;fun_prop
  have E:0<polyCoeff (1/3):=by norm_num [polyCoeff]
  have F:polyCoeff (7/20)<0:=by norm_num [polyCoeff]
  obtain ⟨q,hq,Q⟩:=intermediate_value_Icc' (show (1/3:ℝ)≤7/20 by norm_num)
      C.continuousOn ⟨F.le,E.le⟩
  have p:1/3<q:=lt_of_le_of_ne hq.1 (by intro h;rw [←h] at Q;exact E.ne' Q)
  have r:q<7/20:=lt_of_le_of_ne hq.2 (by intro h;rw [h] at Q;exact F.ne Q)
  have q0:0<q:=by linarith
  have q1:q<1:=by linarith
  let v0:=sqrt (1-q)
  have v0sq:v0^2=1-q:=sq_sqrt (sub_nonneg.mpr q1.le)
  have v0p:0<v0:=sqrt_pos.mpr (sub_pos.mpr q1)
  have v01:v0<1:=by nlinarith [v0sq]
  have d0:d v0=q:=by unfold d;linarith
  have memq:q∈Icc (0:ℝ) 1:=⟨q0.le,q1.le⟩
  refine ⟨v0,v0p,v01,?_,⟨by linarith,by linarith⟩,?_⟩
  · rw [actual_drag_coefficient v0p v01,d0]
    exact Q
  · intro v vp v1
    have memv:d v∈Icc (0:ℝ) 1:=by unfold d;constructor <;>nlinarith
    have E:coefficient v=polyCoeff (d v):=actual_drag_coefficient vp v1
    rw [E]
    constructor
    · constructor
      · intro H
        by_contra! V
        have W:d v≤q:=by unfold d at *;nlinarith [mul_nonneg (sub_nonneg.mpr V) (add_nonneg vp.le v0p.le)]
        have B:=strictly_decreasing.antitoneOn memv memq W
        linarith
      · intro H
        have W:q<d v:=by unfold d;nlinarith [mul_pos (sub_pos.mpr H) (add_pos vp v0p)]
        have B:=strictly_decreasing memq memv W
        linarith
    · constructor
      · constructor
        · intro H
          by_contra! V
          have W:q≤d v:=by unfold d;nlinarith [mul_nonneg (sub_nonneg.mpr V) (add_nonneg vp.le v0p.le)]
          have B:=strictly_decreasing.antitoneOn memq memv W
          linarith
        · intro H
          have W:d v<q:=by unfold d;nlinarith [mul_pos (sub_pos.mpr H) (add_pos vp v0p)]
          have B:=strictly_decreasing memv memq W
          linarith
      · constructor
        · intro H
          have D:=strictly_decreasing.injOn memv memq (H.trans Q.symm)
          unfold d at D
          nlinarith [v0sq,sq_nonneg (v-v0)]
        · rintro rfl;rw [d0,Q]
#print axioms strictly_decreasing
#print axioms unique_zero
#print axioms unique_velocity_sign
end AdS5CFT4.Gauge.R4Trailing
