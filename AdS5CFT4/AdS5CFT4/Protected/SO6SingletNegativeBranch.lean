import AdS5CFT4.Protected.SO6SingletCharacteristic
import Mathlib.Topology.Order.IntermediateValue
/-! The anomalous dimension branch emerging from the planar zero
is genuinely negative at finite rank ≥4. Its scaled root tends to
−20 as N grows, independently of extracting a full symbolic quartic
solution. This is a perturbative one-loop statement. -/
noncomputable section
namespace AdS5CFT4.Protected.SixSinglet
open Set
def smallChar(u y:ℝ):ℝ:=
 u^3*y^4-25*u^2*y^3+(188*u-160*u^2)*y^2-(384-1760*u)*y-7680

lemma actual_rescale(u y:ℝ):characteristic u (u*y)=u*smallChar u y:=by
 unfold characteristic smallChar;ring

lemma branch_left_positive(u:ℝ)(U:0<u)(V:u≤1/16):
 0<smallChar u (-40):=by
 unfold smallChar
 have Q:0≤188*u-160*u^2:=by nlinarith [mul_nonneg U.le (sub_nonneg.mpr V)]
 have P:0≤u^3*(-40:ℝ)^4:=by positivity
 have R:0≤ -25*u^2*(-40:ℝ)^3:=by norm_num;positivity
 nlinarith [mul_nonneg Q (sq_nonneg (-40:ℝ))]

theorem actual_small_root(u:ℝ)(U:0<u)(V:u≤1/16):
 ∃ y:ℝ,-40<y∧y<0∧smallChar u y=0∧characteristic u (u*y)=0:=by
 have G:Continuous (smallChar u):=by unfold smallChar;fun_prop
 have L:=branch_left_positive u U V
 have R:smallChar u 0= -7680:=by simp [smallChar]
 obtain ⟨y,H,E⟩:=intermediate_value_Icc' (show (-40:ℝ)≤0 by norm_num) G.continuousOn
  (show (0:ℝ)∈Icc (smallChar u 0) (smallChar u (-40)) from ⟨by rw [R];norm_num,L.le⟩)
 have HL:-40<y:=by
   by_contra! Q
   have J:y= -40:=le_antisymm Q H.1
   rw [J] at E;linarith
 have HR:y<0:=by
   by_contra! Q
   have J:y=0:=le_antisymm H.2 Q
   rw [J,R] at E;norm_num at E
 exact ⟨y,HL,HR,E,by rw [actual_rescale,E,mul_zero]⟩

lemma small_root_error(u y:ℝ)(U:0≤u)(V:u≤1/16)(H:-40≤y)(J:y≤0)
 (E:smallChar u y=0):|y+20|≤2000*u:=by
 have Q:0≤188*u-160*u^2:=by nlinarith [mul_nonneg U (sub_nonneg.mpr V)]
 have U2:u^2≤u/16:=by nlinarith [mul_nonneg U (sub_nonneg.mpr V)]
 have U3:u^3≤u/256:=by
   have F:=mul_le_mul_of_nonneg_right U2 U
   nlinarith
 have Y2:y^2≤1600:=by nlinarith [mul_nonneg (sub_nonneg.mpr J) (show 0≤y+40 by linarith)]
 have Y3:-(y^3)≤64000:=by
  have F:=mul_le_mul_of_nonneg_right (show -y≤40 by linarith) (sq_nonneg y)
  nlinarith
 have Y4:y^4≤2560000:=by
  have F:=mul_le_mul_of_nonneg_left Y2 (sq_nonneg y)
  nlinarith
 have B1:u^3*y^4≤10000*u:=by
   have F:=mul_le_mul_of_nonneg_left Y4 (show 0≤u^3 by positivity)
   nlinarith
 have B2: -25*u^2*y^3≤100000*u:=by
   have F:=mul_le_mul_of_nonneg_left Y3 (show 0≤25*u^2 by positivity)
   nlinarith
 have B3:(188*u-160*u^2)*y^2≤300800*u:=by
   have F:=mul_le_mul_of_nonneg_left Y2 Q
   nlinarith [sq_nonneg u]
 have B4: -70400*u≤1760*u*y:=by
   nlinarith [mul_le_mul_of_nonneg_left H U]
 have P1:0≤u^3*y^4:=by positivity
 have P2:0≤ -25*u^2*y^3:=by
   have Y:y^3≤0:=by nlinarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg y) J]
   nlinarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg u) Y]
 have P3:0≤(188*u-160*u^2)*y^2:=mul_nonneg Q (sq_nonneg y)
 have P4:1760*u*y≤0:=by nlinarith [mul_nonpos_of_nonneg_of_nonpos U J]
 unfold smallChar at E
 rw [abs_le]
 constructor <;>nlinarith

#print axioms actual_small_root
#print axioms small_root_error
end AdS5CFT4.Protected.SixSinglet
