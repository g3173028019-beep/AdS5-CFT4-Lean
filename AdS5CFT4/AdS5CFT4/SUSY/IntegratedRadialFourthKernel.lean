import AdS5CFT4.SUSY.IntegratedRadialTailKernel
import AdS5CFT4.SUSY.IntegratedRadialBoxLog
/-! Actual full I4 kernel relative to I2, including the nontrivial
physical barred scalar box and U+V+1 weight. Signs of angular
descendants are not assumed; the omitted contribution is majorized
in absolute value using the true logarithmic box bound. -/
noncomputable section
namespace AdS5CFT4.SUSY.IntegratedRadial
open Real Filter Set MeasureTheory PositiveCrossing RadialAngular
open scoped Topology Classical

def radialK4(r η:ℝ):ℝ:=16*(1+radialU r η+radialV r η)*actualD1111 r η*radialK2 r η
theorem actual_K4_to_K2{r η:ℝ}(hr:0<r)(hr':r<1)(hη:|η|<1):
 (96/π)*(zOf (rhoC r η)).im^2*Complex.normSq (zPrime (rhoC r η))*
 (r/rootEta η)/(Complex.normSq (zOf (rhoC r η)))^4*
 (1+radialU r η+radialV r η)*actualD1111 r η=radialK4 r η:=by
 rw [show (96/π:ℝ)=16*(6/π) by ring]
 unfold radialK4
 calc
   _=16*(1+radialU r η+radialV r η)*actualD1111 r η*
   ((6/π)*(zOf (rhoC r η)).im^2*Complex.normSq (zPrime (rhoC r η))*
 (r/rootEta η)/(Complex.normSq (zOf (rhoC r η)))^4):=by ring
   _=_:=by rw [actual_radial_K2 hr hr' hη]
lemma box_prefactor_bound{r η:ℝ}(hr:0<r)(hR:r≤1/3)(hη:|η|≤1):
 ‖16*(1+radialU r η+radialV r η)*actualD1111 r η‖≤6656*boxLogMajor r:=by
 obtain ⟨A,B,C,D⟩:=radialUV_box_bounds hr hR hη
 have U:0≤radialU r η:=(sq_nonneg r).trans A
 have P:0≤16*(1+radialU r η+radialV r η):=by positivity
 have Q:16*(1+radialU r η+radialV r η)≤16*26:=by linarith
 have S:=box_log_major_nonneg hr (by linarith)
 rw [norm_mul,Real.norm_of_nonneg P]
 calc
   _≤(16*26)*‖actualD1111 r η‖:=mul_le_mul_of_nonneg_right Q (norm_nonneg _)
   _≤(16*26)*(16*boxLogMajor r):=
       mul_le_mul_of_nonneg_left (actual_box_abs_bound hr hR hη).2 (by norm_num)
   _=_:=by ring
def radialTailMajorant4(c E r η:ℝ):ℝ:=6656*boxLogMajor r*radialTailMajorant c E r η

theorem actual_I4_integrand_tail{ι:Type*}(d:ι→AngularDatum)(w:∀i,WideRead (d i).toDatum)(c:ℝ)
    (cross:HasSum (fun i=>weight (d i).toDatum*wideKernel (w i).low (w i).high) (wideShortSource c))
    (R:AngularCell ι→Prop){r η E:ℝ}(hr:0<r)(hR:r≤1/3)(hη:|η|≤1)
    (energy:∀p,R p→E+4≤cellEnergy (baseData d) p.1):
 ‖radialK4 r η*wideOmittedLong d R r η‖≤radialTailMajorant4 c E r η:=by
 have H:=actual_integrand_tail_majorant d w c cross R hr hR hη energy
 unfold radialK4 radialTailMajorant4
 rw [mul_assoc,norm_mul]
 calc
   _≤(6656*boxLogMajor r)*‖radialK2 r η*wideOmittedLong d R r η‖:=
     mul_le_mul_of_nonneg_right (box_prefactor_bound hr hR hη) (norm_nonneg _)
   _≤_:=mul_le_mul_of_nonneg_left H
     (mul_nonneg (by norm_num) (box_log_major_nonneg hr (by linarith)))
lemma radialK4_measurable:Measurable (fun z:ℝ×ℝ=>radialK4 z.1 z.2):=by
 have P:Measurable (fun z:ℝ×ℝ=>16*(1+radialU z.1 z.2+radialV z.1 z.2)):=by
   unfold radialU radialV denPlus denMinus;fun_prop
 have Q:Measurable (fun z:ℝ×ℝ=>radialK2 z.1 z.2):=by
   unfold radialK2 rootEta denPlus denMinus;fun_prop
 exact (P.mul actualD1111_measurable).mul Q
#print axioms actual_K4_to_K2
#print axioms actual_I4_integrand_tail
end AdS5CFT4.SUSY.IntegratedRadial
