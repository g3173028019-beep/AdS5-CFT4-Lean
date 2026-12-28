import AdS5CFT4.Protected.InstantonTwentyRealOPELog
import AdS5CFT4.Protected.GlobalQuarticShapeL1
/-! Uniform lower-twist absence in the actual positive-cross-ratio
profile. This does not infer an all-angle absence solely from
the special V=1 return of a spin-zero projection. -/
noncomputable section
namespace AdS5CFT4.Protected.InstantonTwentyOPE
open Real MeasureTheory Filter Set
open AdS5CFT4.Protected.Witten.Contact AdS5CFT4.Protected.Witten.Contact.Four
open AdS5CFT4.Protected.Witten.Contact.Four.Mellin
open scoped Topology

theorem contact_bound {U V c:ℝ}(hU:0<U)(hc:0<c)(hc1:c≤1)(hcV:c≤V):
 0≤contactProfile 4 U V ∧ contactProfile 4 U V≤c^(-(8:ℝ))*contactProfile 4 U 1:=by
 have hV:0<V:=hc.trans_le hcV
 have A:∀ᵐ a:Shape ∂triples,0≤shape 4 U V a ∧
     shape 4 U V a≤c^(-(8:ℝ))*shape 4 U 1 a:=by
  filter_upwards [cone_ae] with a ha
  have hx:0<a.2.2:=ha.2.2
  have hy:0<a.1:=ha.1
  have hz:0<a.2.1:=ha.2.1
  let X:=a.2.2
  let Y:=a.1
  let Z:=a.2.1
  have Q1:0<Q U 1 X Y Z:=by unfold Q;positivity
  have QV:0<Q U V X Y Z:=by unfold Q;positivity
  have H:c*Q U 1 X Y Z≤Q U V X Y Z:=by
   unfold Q
   calc c*(U*X*Y+1*X+X*Z+Y*Z+Y+Z)
       =c*(U*X*Y)+c*X+c*(X*Z)+c*(Y*Z)+c*Y+c*Z:=by ring
    _≤ U*X*Y+V*X+X*Z+Y*Z+Y+Z:=by
      linarith [mul_le_of_le_one_left (show 0≤U*X*Y by positivity) hc1,
        mul_le_mul_of_nonneg_right hcV (show 0≤X by exact hx.le),
        mul_le_of_le_one_left (show 0≤X*Z by positivity) hc1,
        mul_le_of_le_one_left (show 0≤Y*Z by positivity) hc1,
        mul_le_of_le_one_left (show 0≤Y by exact hy.le) hc1,
        mul_le_of_le_one_left (show 0≤Z by exact hz.le) hc1]
  constructor
  · unfold shape;positivity
  · have R:=rpow_le_rpow_of_nonpos (mul_pos hc Q1) H (by norm_num : -(8:ℝ)≤0)
    rw [mul_rpow hc.le Q1.le] at R
    unfold shape
    change a.2.2^((4:ℝ)-1)*a.1^((4:ℝ)-1)*a.2.1^((4:ℝ)-1)*(Q U V X Y Z)^(-2*4)≤_
    rw [show (-2*(4:ℝ))=-8 by ring]
    calc _≤a.2.2^((4:ℝ)-1)*a.1^((4:ℝ)-1)*a.2.1^((4:ℝ)-1)*(c^(-(8:ℝ))*(Q U 1 X Y Z)^(-(8:ℝ))):=
       mul_le_mul_of_nonneg_left R (by positivity)
     _=_:=by dsimp [X,Y,Z];ring
 have L1:=actual_shape_L1 (by norm_num : (0:ℝ)<4) hU hV
 have L2:=actual_shape_L1 (by norm_num : (0:ℝ)<4) hU (by norm_num: (0:ℝ)<1)
 have B:0≤(amplitude 4)*Real.Gamma (2*4):=by
  rw [AdS5CFT4.Localization.BPSTTwentyMellin.coefficient]
  have H:=Gamma_pos_of_pos (show (0:ℝ)<2*4 by norm_num)
  positivity
 constructor
 · unfold contactProfile profile
   exact mul_nonneg B (integral_nonneg_of_ae (A.mono (fun _ h=>h.1)))
 · unfold contactProfile profile
   have E:=integral_mono_ae L1 (L2.const_mul (c^(-(8:ℝ)))) (A.mono (fun _ h=>h.2))
   rw [integral_const_mul] at E
   calc _≤(amplitude 4*Gamma (2*4))*(c^(-(8:ℝ))*∫a,shape 4 U 1 a ∂triples):=mul_le_mul_of_nonneg_left E B
    _=_:=by ring

theorem uniform_no_lower(k j:ℕ)(hj:j<k)(V:ℝ→ℝ){c:ℝ}(hc:0<c)(hc1:c≤1)
 (H:∀ᶠ u in 𝓝[>] (0:ℝ),c≤V u):
 Tendsto (fun u:ℝ=>u^k*contactProfile 4 u (V u)/u^j) (𝓝[>] 0) (𝓝 0):=by
 have B:= (lower_power_absence k j hj).const_mul (c^(-(8:ℝ)))
 rw [mul_zero] at B
 apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds B
 · filter_upwards [self_mem_nhdsWithin,H] with u hu hv
   have hU:0<u:=hu
   exact div_nonneg (mul_nonneg (pow_nonneg hU.le _) (contact_bound hU hc hc1 hv).1) (pow_nonneg hU.le _)
 · filter_upwards [self_mem_nhdsWithin,H] with u hu hv
   have hU:0<u:=hu
   calc _≤u^k*(c^(-(8:ℝ))*contactProfile 4 u 1)/u^j:=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (contact_bound hU hc hc1 hv).2 (pow_nonneg hU.le _)) (pow_nonneg hU.le _)
    _=_:=by ring

#print axioms contact_bound
#print axioms uniform_no_lower
end AdS5CFT4.Protected.InstantonTwentyOPE
