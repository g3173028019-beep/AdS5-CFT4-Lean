import AdS5CFT4.SUSY.IntegratedRadialTailKernel
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.Prod
/-! Genuine integrated bootstrap truncation bound: the omitted
physical angular long-block sum is absolutely integrable on any
measurable folded region contained in 0<r≤b≤1/3, −1≤η≤1.
Evaluate its positive radial/angle majorant exactly. The only
reference amplitude is the actual BRR short crossing source. -/
noncomputable section
namespace AdS5CFT4.SUSY.IntegratedRadial
open Real Set Filter MeasureTheory PositiveCrossing RadialAngular
open scoped Topology Classical Interval

def radialBox(b:ℝ):Set (ℝ×ℝ):=Ioc 0 b ×ˢ Icc (-1) 1
lemma radialBox_measurable(b:ℝ):MeasurableSet (radialBox b):=measurableSet_Ioc.prod measurableSet_Icc

lemma tail_majorant_integrable(c E b:ℝ)(hE:0<E):
 IntegrableOn (fun z:ℝ×ℝ=>radialTailMajorant c E z.1 z.2) (radialBox b):=by
 have R:IntegrableOn (fun r:ℝ=>r^(E-1)) (Ioc 0 b):=
   (intervalIntegral.intervalIntegrable_rpow' (a:=0) (b:=b) (by linarith:E-1> -1)).1
 have A:IntegrableOn rootEta (Icc (-1) 1):=by
   have C:Continuous rootEta:=by unfold rootEta;fun_prop
   exact C.continuousOn.integrableOn_Icc
 unfold IntegrableOn radialBox
 rw [Measure.volume_eq_prod,←Measure.prod_restrict]
 exact (R.const_mul (tailScale c E)).mul_prod A

lemma radial_majorant_integral(E b:ℝ)(hE:0<E)(hb:0<b):
 (∫r:ℝ in Ioc 0 b,r^(E-1))=b^E/E:=by
 rw [←intervalIntegral.integral_of_le hb.le,integral_rpow (Or.inl (by linarith:E-1> -1)),show E-1+1=E by ring]
 rw [zero_rpow hE.ne',sub_zero]
lemma angular_majorant_integral:(∫η:ℝ in Icc (-1) 1,rootEta η)=π/2:=by
 rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le (by norm_num:(-1:ℝ)≤1)]
 exact integral_sqrt_one_sub_sq

theorem actual_box_tail_majorant(c E b:ℝ)(hE:0<E)(hb:0<b):
 (∫z in radialBox b,radialTailMajorant c E z.1 z.2)=
 (25/108)*(15000*wideShortSource c)*(b/wideHigh)^E/E:=by
 unfold radialBox radialTailMajorant
 rw [Measure.volume_eq_prod]
 rw [setIntegral_prod_mul (fun r:ℝ=>tailScale c E*r^(E-1)) rootEta]
 rw [integral_const_mul,radial_majorant_integral E b hE hb,angular_majorant_integral]
 unfold tailScale
 rw [div_rpow hb.le wideHigh_pos.le,rpow_add wideHigh_pos,show (4:ℝ)=(4:ℕ) by norm_num,rpow_natCast]
 rw [show wideHigh^4=(1/16:ℝ) by rw [wideHigh_exact];norm_num]
 field_simp [Real.pi_ne_zero,hE.ne',(rpow_pos_of_pos wideHigh_pos E).ne'] <;>ring

lemma tail_majorant_nonneg(c E b:ℝ)(hc:0≤wideShortSource c)(z:ℝ×ℝ)(hz:z∈radialBox b):
 0≤radialTailMajorant c E z.1 z.2:=by
 have hr:0<z.1:=hz.1.1
 unfold radialTailMajorant tailScale
 positivity [Real.pi_pos,wideHigh_pos,rootEta_nonneg z.2,rpow_nonneg hr.le (E-1)]

def omittedI2{ι:Type*}(d:ι→AngularDatum)(R:AngularCell ι→Prop)(D:Set (ℝ×ℝ)):ℝ:=
 -(∫z in D,radialK2 z.1 z.2*wideOmittedLong d R z.1 z.2)

theorem actual_integrated_tail{ι:Type*}[Countable ι](d:ι→AngularDatum)(w:∀i,WideRead (d i).toDatum)(c:ℝ)
    (cross:HasSum (fun i=>weight (d i).toDatum*wideKernel (w i).low (w i).high) (wideShortSource c))
    (R:AngularCell ι→Prop){E b:ℝ}(hE:0<E)(hb:0<b)(hb':b≤1/3)
    (energy:∀p,R p→E+4≤cellEnergy (baseData d) p.1)
    (D:Set (ℝ×ℝ))(hD:MeasurableSet D)(subD:D⊆radialBox b):
 IntegrableOn (fun z:ℝ×ℝ=>radialK2 z.1 z.2*wideOmittedLong d R z.1 z.2) D∧
 ‖omittedI2 d R D‖≤(25/108)*(15000*wideShortSource c)*(b/wideHigh)^E/E:=by
 have Csource:0≤wideShortSource c:=(wide_reference_bound (baseData d) w c cross).1
 have M:=tail_majorant_integrable c E b hE
 have Md:=M.mono_set subD
 have H:∀ᵐz ∂volume.restrict D,‖radialK2 z.1 z.2*wideOmittedLong d R z.1 z.2‖≤radialTailMajorant c E z.1 z.2:=by
   filter_upwards [ae_restrict_mem hD] with z hz
   have Q:=subD hz
   exact actual_integrand_tail_majorant d w c cross R Q.1.1 (Q.1.2.trans hb') (abs_le.mpr Q.2) energy
 have K:Measurable (fun z:ℝ×ℝ=>radialK2 z.1 z.2):=by
   unfold radialK2 rootEta denPlus denMinus
   fun_prop
 have X:Measurable (fun z:ℝ×ℝ=>radialK2 z.1 z.2*wideOmittedLong d R z.1 z.2):=
   K.mul (wide_omitted_measurable d R)
 have Y:IntegrableOn (fun z:ℝ×ℝ=>radialK2 z.1 z.2*wideOmittedLong d R z.1 z.2) D:=
   Md.mono' X.aestronglyMeasurable H
 refine ⟨Y,?_⟩
 have N:0≤ᵐ[volume.restrict (radialBox b)] fun z=>radialTailMajorant c E z.1 z.2:=by
   filter_upwards [ae_restrict_mem (radialBox_measurable b)] with z hz
   exact tail_majorant_nonneg c E b Csource z hz
 rw [omittedI2,norm_neg]
 calc
   _≤∫z in D,‖radialK2 z.1 z.2*wideOmittedLong d R z.1 z.2‖:=norm_integral_le_integral_norm _
   _≤∫z in D,radialTailMajorant c E z.1 z.2:=integral_mono_ae Y.norm Md H
   _≤∫z in radialBox b,radialTailMajorant c E z.1 z.2:=setIntegral_mono_set M N subD.eventuallySubset
   _=_:=actual_box_tail_majorant c E b hE hb

theorem actual_integrated_tail_uniform{ι:Type*}[Countable ι](d:ι→AngularDatum)(w:∀i,WideRead (d i).toDatum)(c:ℝ)
    (cross:HasSum (fun i=>weight (d i).toDatum*wideKernel (w i).low (w i).high) (wideShortSource c))
    (R:AngularCell ι→Prop){E:ℝ}(hE:0<E)
    (energy:∀p,R p→E+4≤cellEnergy (baseData d) p.1)
    (D:Set (ℝ×ℝ))(hD:MeasurableSet D)(subD:D⊆radialBox (1/3)):
 ‖omittedI2 d R D‖≤(31250/9)*wideShortSource c*(2/3:ℝ)^E/E:=by
 have H:=(actual_integrated_tail d w c cross R hE (by norm_num:0<(1/3:ℝ)) le_rfl energy D hD subD).2
 rw [wideHigh_exact] at H
 convert H using 1 <;>norm_num <;>ring
#print axioms actual_box_tail_majorant
#print axioms actual_integrated_tail
#print axioms actual_integrated_tail_uniform
end AdS5CFT4.SUSY.IntegratedRadial
