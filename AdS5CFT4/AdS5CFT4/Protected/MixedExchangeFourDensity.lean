import AdS5CFT4.Protected.MixedExchangeGreen
import AdS5CFT4.Protected.FourPointD

/-! Actual mixed scalar two-vertex diagram with external weights
(2,2,p,p), exchanged between the (2,p) pairs (a,c),(b,e).
The internal line is the genuine sphere-averaged Green just proved.
After its convolution the four original legs have weights (2,1,p,p−1)
with explicit 1/[4(p−1)|b−e|²] factor. Absolute convergence follows
by the actual pointwise maximum estimate of the two shifted legs
against two integrable unequal-weight three-point diagrams. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.MixedExchange
open Real MeasureTheory Set Filter
open AdS5CFT4.Protected.Witten AdS5CFT4.Protected.Witten.Contact Four

def shiftedDensity(p:ℝ)(a b c e:E4)(P:Point 4):ℝ:=
 P.1^(-(5:ℝ))*Kraw 2 P.1 P.2 a*Kraw 1 P.1 P.2 b*Kraw p P.1 P.2 c*Kraw (p-1) P.1 P.2 e

def diagram(m:ℕ)(a b c e:E4):ℝ:=∫P:Point 4,sourcePair m a c P*
 (∫Q:Point 4,green m P.1 Q.1 P.2 Q.2*sourcePair m b e Q ∂halfSpace 4) ∂halfSpace 4
lemma kraw_tmp(d:ℝ){z:ℝ}(hz:0<z)(u a:E4):Kraw d z u a=Extreme.leg d a z u:=Four.Derivative.kpow hz d u a
private def tripleData(p:ℝ)(hp:1<p):Data 4:=⟨1,p-1,1,by norm_num,sub_pos.mpr hp,by norm_num,by norm_num;linarith⟩
lemma shifted_max(p k l:ℝ)(hp:1<p)(hk:0<k)(hl:0<l):k^(1:ℝ)*l^(p-1)≤k^p+l^p:=by
 by_cases H:k≤l
 · calc _≤l^(1:ℝ)*l^(p-1):=mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hk.le H (by norm_num)) (rpow_nonneg hl.le _)
       _=l^p:=by rw [←rpow_add hl];congr 1;ring
       _≤_:=le_add_of_nonneg_left (rpow_nonneg hk.le _)
 · have J:l≤k:=le_of_not_ge H
   calc _≤k^(1:ℝ)*k^(p-1):=mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hl.le J (by linarith)) (rpow_nonneg hk.le _)
       _=k^p:=by rw [←rpow_add hk];congr 1;ring
       _≤_:=le_add_of_nonneg_right (rpow_nonneg hl.le _)
lemma shifted_density_pos(p:ℝ)(a b c e:E4){P:Point 4}(hz:0<P.1):0<shiftedDensity p a b c e P:=by unfold shiftedDensity Kraw;positivity

theorem shifted_density_L1{p:ℝ}(hp:1<p){a b c e:E4}(h:separated a b c e):Integrable (shiftedDensity p a b c e) (halfSpace 4):=by
 let d:=tripleData p hp
 have H:Integrable (fun P=>fullDensity d a b c P+fullDensity d a e c P) (halfSpace 4):=
  (full_integrable d h.1 h.2.2.2.1 h.2.1).add (full_integrable d h.2.2.1 h.2.2.2.2.2.symm h.2.1)
 apply H.mono' (by unfold shiftedDensity Kraw;fun_prop)
 filter_upwards [Four.Derivative.positive_height] with P hz
 rw [Real.norm_of_nonneg (shifted_density_pos p a b c e hz).le]
 let B:=P.1/(dist P.2 b^2+P.1^2)
 let E:=P.1/(dist P.2 e^2+P.1^2)
 have I:=shifted_max p B E hp (by unfold B;positivity) (by unfold E;positivity)
 change shiftedDensity p a b c e P ≤ fullDensity d a b c P+fullDensity d a e c P
 unfold fullDensity shiftedDensity d tripleData
 norm_num only [Data.a,Data.b,Data.c,one_add_one_eq_two,show 1+(p-1)=p by ring,show p-1+1=p by ring,Nat.cast_ofNat,show (4:ℝ)+1=5 by norm_num]
 have C:0≤P.1^(-(5:ℝ))*Kraw 2 P.1 P.2 a*Kraw p P.1 P.2 c:=by unfold Kraw;positivity
 have J:=mul_le_mul_of_nonneg_left I C
 unfold B E at J;unfold Kraw at J ⊢
 nlinarith only [J]

lemma halfSpace_nonzero:(halfSpace 4)≠0:=by
  intro e
  have m:=congrArg (fun μ:Measure (Point 4)=>μ ((Ioo (1:ℝ) 2) ×ˢ (Metric.ball (0:E4) 1))) e
  change (halfSpace 4) ((Ioo (1:ℝ) 2) ×ˢ (Metric.ball (0:E4) 1))=0 at m
  rw [halfSpace,Measure.prod_prod,rayMeasure,Measure.restrict_apply measurableSet_Ioo,
    inter_eq_self_of_subset_left (show Ioo (1:ℝ) 2⊆Ioi 0 from fun _ h=>lt_trans zero_lt_one h.1)] at m
  exact (mul_ne_zero ((isOpen_Ioo.measure_pos _ ⟨3/2,by norm_num,by norm_num⟩).ne') ((Metric.isOpen_ball.measure_pos _ ⟨0,by simp⟩).ne')) m
lemma shifted_density_integral_pos{p:ℝ}(hp:1<p){a b c e:E4}(h:separated a b c e):0<∫P,shiftedDensity p a b c e P ∂halfSpace 4:=by
 have P:=Four.Derivative.positive_height.mono (fun P hz=>shifted_density_pos p a b c e hz)
 apply (integral_pos_iff_support_of_nonneg_ae (P.mono fun _ h=>h.le) (shifted_density_L1 hp h)).mpr
 have E:Function.support (shiftedDensity p a b c e)=ᵐ[halfSpace 4] univ:=P.mono (fun P h=>by simp [Function.mem_support,h.ne'])
 rw [measure_congr E];exact Measure.measure_univ_pos.mpr halfSpace_nonzero

theorem actual_two_vertex(m:ℕ){a b c e:E4}(h:separated a b c e):
 Integrable (fun P:Point 4=>sourcePair m a c P*(∫Q:Point 4,green m P.1 Q.1 P.2 Q.2*sourcePair m b e Q ∂halfSpace 4)) (halfSpace 4) ∧
 diagram m a b c e=(4*((charge m:ℝ)-1)*dist b e^2)⁻¹*∫P,shiftedDensity (charge m:ℝ) a b c e P ∂halfSpace 4:=by
 let k:ℝ:=(4*((charge m:ℝ)-1)*dist b e^2)⁻¹
 have E:∀ᵐ P:Point 4 ∂halfSpace 4, k*shiftedDensity (charge m:ℝ) a b c e P=
  sourcePair m a c P*(∫Q:Point 4,green m P.1 Q.1 P.2 Q.2*sourcePair m b e Q ∂halfSpace 4):=by
  filter_upwards [Four.Derivative.positive_height] with P hz
  rw [(actual_bulk_green_convolution m hz P.2 h.2.2.2.2.1).2]
  unfold AdS5CFT4.Protected.MixedExchange.Bulk.reduced sourcePair shiftedDensity k
  rw [kraw_tmp _ hz,kraw_tmp _ hz,kraw_tmp _ hz,kraw_tmp _ hz];ring
 refine ⟨((shifted_density_L1 (charge_gt m) h).const_mul k).congr E,?_⟩
 unfold diagram;rw [←integral_const_mul];exact integral_congr_ae (E.mono fun _ eq=>eq.symm)
#print axioms shifted_density_L1
#print axioms actual_two_vertex
end AdS5CFT4.Protected.Witten.MixedExchange
