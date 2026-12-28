import AdS5CFT4.Protected.InstantonTwentyOPEChannels
import AdS5CFT4.Protected.FourSchwingerD
/-! Actual five-dimensional integral at a fixed Feynman
simplex parameter Q>0. This isolates the coefficient independently
of any normalization of the external four-point source/measure.
The two orders of the positive Schwinger integral are justified. -/
noncomputable section
namespace AdS5CFT4.Protected.InstantonTwentyOPE
open Real MeasureTheory Filter Set
open AdS5CFT4.Protected.Witten.Contact
open AdS5CFT4.Protected.Witten.Contact.Four
open scoped Topology

def fixedKernel(q:ℝ)(c:E4)(P:Point 4):ℝ:=
 P.1^((11:ℝ))*(den P c+q)^(-(16:ℝ))
def schwingerFixed(q:ℝ)(c:E4)(t:ℝ)(P:Point 4):ℝ:=
 P.1^(11:ℝ)*aux 16 (den P c+q) t

lemma at_bulk(q:ℝ)(hq:0<q)(c:E4)(P:Point 4)(hP:0<P.1):
 (∫t,schwingerFixed q c t P ∂rayMeasure)=Gamma 16*fixedKernel q c P:=by
 have H:0<den P c+q:=by unfold den;positivity
 unfold schwingerFixed
 rw [integral_const_mul,aux_int (by norm_num:0<(16:ℝ)) H,fixedKernel]
 ring

lemma split_fixed(q:ℝ)(c:E4)(t:ℝ)(P:Point 4):
 schwingerFixed q c t P=(t^(15:ℝ)*exp (-q*t))*(radialS 4 t P.1*flatS t c P.2):=by
 unfold schwingerFixed aux den radialS flatS
 norm_num only
 rw [dist_eq_norm]
 have H:-( (P.1^2+‖P.2-c‖^2+q)*t)= -q*t+ -t*P.1^2+ -t*‖P.2-c‖^2:=by ring
 rw [H,exp_add,exp_add]
 ring

lemma at_parameter(q:ℝ)(c:E4){t:ℝ}(ht:0<t):
 (∫P,schwingerFixed q c t P ∂(halfSpace 4))=π^2/2*Gamma 6*aux 8 q t:=by
 simp_rw [split_fixed]
 rw [integral_const_mul,integral_prod_mul (radialS 4 t) (flatS t c),radialS_int (by norm_num :1<(4:ℝ)) ht,flatS_int ht]
 unfold aux
 norm_num only
 rw [Real.rpow_neg ht.le]
 norm_num [Real.rpow_ofNat]
 field_simp [ht.ne']

theorem fixed_integrable(q:ℝ)(hq:0<q)(c:E4):
 Integrable (Function.uncurry (schwingerFixed q c)) (rayMeasure.prod (halfSpace 4)):=by
 have ht:∀ᵐ t:ℝ ∂rayMeasure,0<t:=ae_restrict_mem measurableSet_Ioi
 have hp:∀ᵐ P:Point 4 ∂(halfSpace 4),0<P.1:=Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem (μ:=volume) measurableSet_Ioi)
 apply positive_fubini
 · unfold Function.uncurry schwingerFixed aux den;fun_prop
 · filter_upwards [ht] with t T
   filter_upwards [hp] with P P0
   unfold schwingerFixed aux
   positivity
 · filter_upwards [ht] with t T
   rw [at_parameter q c T]
   unfold aux
   positivity [Gamma_pos_of_pos (by norm_num:0<(6:ℝ))]
 · rw [integral_congr_ae (ht.mono (fun t T=>at_parameter q c T))]
   rw [integral_const_mul,aux_int (by norm_num:0<(8:ℝ)) hq]
   positivity [Gamma_pos_of_pos (by norm_num:0<(6:ℝ)),Gamma_pos_of_pos (by norm_num:0<(8:ℝ))]

theorem actual_fixed_5d(q:ℝ)(hq:0<q)(c:E4):
 (∫P,fixedKernel q c P ∂(halfSpace 4))=
   π^2*Gamma 6*Gamma 8/(2*Gamma 16)*q^(-(8:ℝ)):=by
 have H:=integral_integral_swap (fixed_integrable q hq c)
 have ht:∀ᵐ t:ℝ ∂rayMeasure,0<t:=ae_restrict_mem measurableSet_Ioi
 have hp:∀ᵐ P:Point 4 ∂(halfSpace 4),0<P.1:=Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem (μ:=volume) measurableSet_Ioi)
 rw [integral_congr_ae (ht.mono (fun t T=>at_parameter q c T)),
   integral_congr_ae (hp.mono (fun P P0=>at_bulk q hq c P P0))] at H
 rw [integral_const_mul,aux_int (by norm_num :0<(8:ℝ)) hq,integral_const_mul] at H
 have G:Gamma 16≠0:=(Gamma_pos_of_pos (by norm_num)).ne'
 field_simp [G]
 linear_combination -2*H

#print axioms actual_fixed_5d
end AdS5CFT4.Protected.InstantonTwentyOPE
