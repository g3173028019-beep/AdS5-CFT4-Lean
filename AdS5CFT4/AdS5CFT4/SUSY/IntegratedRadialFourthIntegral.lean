import AdS5CFT4.SUSY.IntegratedRadialFourthKernel
import AdS5CFT4.SUSY.IntegratedRadialTailIntegral
import AdS5CFT4.SUSY.IntegratedRadialLogMoment
/-! The actual second integrated constraint I4 has the same
exponentially suppressed physical long OPE truncation tail, with
an extra exactly integrated log-moment from its scalar box kernel. -/
noncomputable section
namespace AdS5CFT4.SUSY.IntegratedRadial
open Real Set Filter MeasureTheory PositiveCrossing RadialAngular
open scoped Topology Classical Interval

def fourthRadFactor(E r:ℝ):ℝ:=r^(E-1)*boxLogMajor r
def boxFactorAtCut(E b:ℝ):ℝ:=2*(-log b+1/E)+log 9+2
lemma fourth_rad_factor_split(E r:ℝ):
 fourthRadFactor E r=2*logMoment E r+(log 9+2)*r^(E-1):=by
 unfold fourthRadFactor boxLogMajor logMoment;ring
lemma fourth_rad_factor_integral(E b:ℝ)(hE:0<E)(hb:0<b):
 IntegrableOn (fourthRadFactor E) (Ioc 0 b)∧
 (∫r in Ioc 0 b,fourthRadFactor E r)=b^E/E*boxFactorAtCut E b:=by
 obtain ⟨M,I⟩:=actual_logMoment E b hE hb
 have R:IntegrableOn (fun r:ℝ=>r^(E-1)) (Ioc 0 b):=
   (intervalIntegral.intervalIntegrable_rpow' (a:=0) (b:=b) (by linarith:E-1> -1)).1
 have F:fourthRadFactor E=(fun r=>2*logMoment E r+(log 9+2)*r^(E-1)):=funext (fourth_rad_factor_split E)
 rw [F]
 refine ⟨(M.const_mul 2).add (R.const_mul _),?_⟩
 rw [integral_add (M.const_mul 2) (R.const_mul _),integral_const_mul,integral_const_mul,I,
      radial_majorant_integral E b hE hb]
 unfold boxFactorAtCut;ring
lemma fourth_majorant_factored(c E:ℝ):
 (fun z:ℝ×ℝ=>radialTailMajorant4 c E z.1 z.2)=
  (fun z:ℝ×ℝ=>(6656*tailScale c E*fourthRadFactor E z.1)*rootEta z.2):=by
 funext z
 unfold radialTailMajorant4 radialTailMajorant fourthRadFactor;ring

theorem fourth_majorant_box(c E b:ℝ)(hE:0<E)(hb:0<b):
 IntegrableOn (fun z:ℝ×ℝ=>radialTailMajorant4 c E z.1 z.2) (radialBox b)∧
 (∫z in radialBox b,radialTailMajorant4 c E z.1 z.2)=
 6656*boxFactorAtCut E b*((25/108)*(15000*wideShortSource c)*(b/wideHigh)^E/E):=by
 obtain ⟨M,I⟩:=fourth_rad_factor_integral E b hE hb
 have A:IntegrableOn rootEta (Icc (-1) 1):=by
   have C:Continuous rootEta:=by unfold rootEta;fun_prop
   exact C.continuousOn.integrableOn_Icc
 refine ⟨?_,?_⟩
 · rw [fourth_majorant_factored];unfold IntegrableOn radialBox
   rw [Measure.volume_eq_prod,←Measure.prod_restrict]
   exact (M.const_mul (6656*tailScale c E)).mul_prod A
 · rw [fourth_majorant_factored]
   unfold radialBox
   rw [Measure.volume_eq_prod,setIntegral_prod_mul (fun r:ℝ=>6656*tailScale c E*fourthRadFactor E r) rootEta,
       integral_const_mul,I,angular_majorant_integral]
   unfold tailScale
   rw [div_rpow hb.le wideHigh_pos.le,rpow_add wideHigh_pos,show (4:ℝ)=(4:ℕ) by norm_num,rpow_natCast]
   rw [show wideHigh^4=(1/16:ℝ) by rw [wideHigh_exact];norm_num]
   field_simp [Real.pi_ne_zero,hE.ne',(rpow_pos_of_pos wideHigh_pos E).ne'] <;>ring

lemma fourth_majorant_nonneg(c E b:ℝ)(hb:b≤1/3)(hc:0≤wideShortSource c)(z:ℝ×ℝ)(hz:z∈radialBox b):
 0≤radialTailMajorant4 c E z.1 z.2:=by
 have hr:0<z.1:=hz.1.1
 have hr':z.1≤1:=by linarith [hz.1.2]
 unfold radialTailMajorant4
 exact mul_nonneg (mul_nonneg (by norm_num) (box_log_major_nonneg hr hr')) (tail_majorant_nonneg c E b hc z hz)
def omittedI4{ι:Type*}(d:ι→AngularDatum)(R:AngularCell ι→Prop)(D:Set (ℝ×ℝ)):ℝ:=
 -(∫z in D,radialK4 z.1 z.2*wideOmittedLong d R z.1 z.2)
theorem actual_integrated_I4_tail{ι:Type*}[Countable ι](d:ι→AngularDatum)(w:∀i,WideRead (d i).toDatum)(c:ℝ)
    (cross:HasSum (fun i=>weight (d i).toDatum*wideKernel (w i).low (w i).high) (wideShortSource c))
    (R:AngularCell ι→Prop){E b:ℝ}(hE:0<E)(hb:0<b)(hb':b≤1/3)
    (energy:∀p,R p→E+4≤cellEnergy (baseData d) p.1)
    (D:Set (ℝ×ℝ))(hD:MeasurableSet D)(subD:D⊆radialBox b):
 IntegrableOn (fun z:ℝ×ℝ=>radialK4 z.1 z.2*wideOmittedLong d R z.1 z.2) D∧
 ‖omittedI4 d R D‖≤
 6656*boxFactorAtCut E b*((25/108)*(15000*wideShortSource c)*(b/wideHigh)^E/E):=by
 have Csource:0≤wideShortSource c:=(wide_reference_bound (baseData d) w c cross).1
 obtain ⟨M,I⟩:=fourth_majorant_box c E b hE hb
 have Md:=M.mono_set subD
 have H:∀ᵐz ∂volume.restrict D,‖radialK4 z.1 z.2*wideOmittedLong d R z.1 z.2‖≤radialTailMajorant4 c E z.1 z.2:=by
   filter_upwards [ae_restrict_mem hD] with z hz
   have Q:=subD hz
   exact actual_I4_integrand_tail d w c cross R Q.1.1 (Q.1.2.trans hb') (abs_le.mpr Q.2) energy
 have X:Measurable (fun z:ℝ×ℝ=>radialK4 z.1 z.2*wideOmittedLong d R z.1 z.2):=
   radialK4_measurable.mul (wide_omitted_measurable d R)
 have Y:IntegrableOn (fun z:ℝ×ℝ=>radialK4 z.1 z.2*wideOmittedLong d R z.1 z.2) D:=
   Md.mono' X.aestronglyMeasurable H
 refine ⟨Y,?_⟩
 have N:0≤ᵐ[volume.restrict (radialBox b)] fun z=>radialTailMajorant4 c E z.1 z.2:=by
   filter_upwards [ae_restrict_mem (radialBox_measurable b)] with z hz
   exact fourth_majorant_nonneg c E b hb' Csource z hz
 rw [omittedI4,norm_neg]
 calc
   _≤∫z in D,‖radialK4 z.1 z.2*wideOmittedLong d R z.1 z.2‖:=norm_integral_le_integral_norm _
   _≤∫z in D,radialTailMajorant4 c E z.1 z.2:=integral_mono_ae Y.norm Md H
   _≤∫z in radialBox b,radialTailMajorant4 c E z.1 z.2:=setIntegral_mono_set M N subD.eventuallySubset
   _=_:=I
#print axioms fourth_majorant_box
#print axioms actual_integrated_I4_tail
end AdS5CFT4.SUSY.IntegratedRadial
