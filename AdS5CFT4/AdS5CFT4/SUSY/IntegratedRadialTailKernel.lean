import AdS5CFT4.SUSY.IntegratedRadialTailCells
import AdS5CFT4.SUSY.IntegratedRadialChart
/-! Actual I₂ radial weight and pointwise absolute tail majorant,
with the positive physical reference at ρ=1/2. Both angular
oscillations and the r^-5 endpoint are controlled, not dropped. -/
noncomputable section
namespace AdS5CFT4.SUSY.IntegratedRadial
open Real Filter Set PositiveCrossing RadialAngular
open scoped Topology Classical

lemma rootEta_nonneg(η:ℝ):0≤rootEta η:=sqrt_nonneg _
lemma K2_nonneg{r η:ℝ}(hr:0<r)(hR:r≤1/3)(hη:|η|≤1):0≤radialK2 r η:=by
 unfold radialK2
 positivity [rootEta_nonneg η,denPlus_pos hr (by linarith) hη,denMinus_pos hr (by linarith) hη]
theorem actual_K2_upper{r η:ℝ}(hr:0<r)(hR:r≤1/3)(hη:|η|≤1):
 radialK2 r η≤(3/(128*π))*(100/81)*rootEta η/r^5:=by
 have H:=abs_le.mp hη
 have A:0≤denPlus r η*denMinus r η:=mul_nonneg (denPlus_pos hr (by linarith) hη).le (denMinus_pos hr (by linarith) hη).le
 have B:denPlus r η*denMinus r η≤(1+r^2)^2:=by
   unfold denPlus denMinus
   nlinarith [sq_nonneg (r*η)]
 have C:(1+r^2)^2≤100/81:=by
   have E:=pow_le_pow_left₀ hr.le hR 2
   have F:=pow_le_pow_left₀ (by positivity:0≤1+r^2) (show 1+r^2≤10/9 by nlinarith) 2
   norm_num at F;exact F
 have J:(1-r^2)^2≤1:=by
   have P:0≤1-r^2:=by nlinarith [pow_le_pow_left₀ hr.le hR 2]
   simpa using pow_le_pow_left₀ P (show 1-r^2≤1 by nlinarith) 2
 have L:0≤(3/(128*π))*rootEta η:=mul_nonneg (by positivity) (rootEta_nonneg η)
 have M:0≤r^5:=pow_nonneg hr.le _
 unfold radialK2
 calc
   _≤(3/(128*π))*rootEta η*1*(denPlus r η*denMinus r η)/r^5:=
       div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left J L) A) M
   _≤(3/(128*π))*rootEta η*1*(100/81)/r^5:=
       div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (B.trans C) (mul_nonneg L (by norm_num))) M
   _=_:=by ring
def tailScale(c E:ℝ):ℝ:=(3/(128*π))*(100/81)*(15000*wideShortSource c)/wideHigh^(E+4)
def radialTailMajorant(c E r η:ℝ):ℝ:=tailScale c E*r^(E-1)*rootEta η
lemma actual_tail_power{r E:ℝ}(hr:0<r):
 (r/wideHigh)^(E+4)/r^5=r^(E-1)/wideHigh^(E+4):=by
 rw [div_rpow hr.le wideHigh_pos.le]
 have H:r^(E+4)=r^(E-1)*r^5:=by
   rw [show E+4=E-1+5 by ring,rpow_add hr,show (5:ℝ)=(5:ℕ) by norm_num,rpow_natCast]
 rw [H]
 field_simp [hr.ne',(rpow_pos_of_pos wideHigh_pos _).ne']

theorem actual_integrand_tail_majorant{ι:Type*}(d:ι→AngularDatum)(w:∀i,WideRead (d i).toDatum)(c:ℝ)
    (cross:HasSum (fun i=>weight (d i).toDatum*wideKernel (w i).low (w i).high) (wideShortSource c))
    (R:AngularCell ι→Prop){r η E:ℝ}(hr:0<r)(hR:r≤1/3)(hη:|η|≤1)
    (energy:∀p,R p→E+4≤cellEnergy (baseData d) p.1):
 ‖radialK2 r η*wideOmittedLong d R r η‖≤radialTailMajorant c E r η:=by
 have H:r≤wideHigh:=by rw [wideHigh_exact];linarith
 have Csource:0≤wideShortSource c:=(wide_reference_bound (baseData d) w c cross).1
 have B:0≤(r/wideHigh)^(E+4)*(15000*wideShortSource c):=by positivity [wideHigh_pos]
 have A:= (wide_omitted_absolute d w c cross R (η:=η) hr H energy).2
 rw [norm_mul,Real.norm_of_nonneg (K2_nonneg hr hR hη)]
 calc
   _≤radialK2 r η*((r/wideHigh)^(E+4)*(15000*wideShortSource c)):=
     mul_le_mul_of_nonneg_left A (K2_nonneg hr hR hη)
   _≤((3/(128*π))*(100/81)*rootEta η/r^5)*((r/wideHigh)^(E+4)*(15000*wideShortSource c)):=
     mul_le_mul_of_nonneg_right (actual_K2_upper hr hR hη) B
   _=(3/(128*π))*(100/81)*(15000*wideShortSource c)*rootEta η*((r/wideHigh)^(E+4)/r^5):=by ring
   _=_:=by rw [actual_tail_power hr];unfold radialTailMajorant tailScale;ring

#print axioms actual_K2_upper
#print axioms actual_integrand_tail_majorant
end AdS5CFT4.SUSY.IntegratedRadial
