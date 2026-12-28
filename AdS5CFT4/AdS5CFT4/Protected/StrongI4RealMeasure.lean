import AdS5CFT4.Protected.StrongI4RealPrimitive
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Absolute measured real I4 supergravity endpoint. The actual
nonnegative density is the derivative of a continuous extension:
this avoids subtracting separate endpoint-divergent integrals. -/
noncomputable section
namespace AdS5CFT4.Protected.StrongI4
open Real Set Filter MeasureTheory
open scoped Topology
open AdS5CFT4.Perturbative.KonishiLadder
open AdS5CFT4.Perturbative.BES (zeta)

def ratio (x:ℝ):ℝ:=log (1-x)/x
lemma id_zero:Tendsto (fun x:ℝ=>x) (𝓝[>] 0) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
lemma one_sub_zero:Tendsto (fun x:ℝ=>1-x) (𝓝[>] 0) (𝓝 1):=by simpa using id_zero.const_sub 1
lemma small_log:Tendsto (fun x:ℝ=>log (1-x)) (𝓝[>] 0) (𝓝 0):=by
 simpa [Function.comp_def] using (Real.continuousAt_log (by norm_num:(1:ℝ)≠0)).tendsto.comp one_sub_zero
lemma logmul_zero:Tendsto (fun x:ℝ=>x*log x) (𝓝[>] 0) (𝓝 0):=by
 simpa [rpow_one,mul_comm] using tendsto_log_mul_rpow_nhdsGT_zero (r:=1) (by norm_num)
lemma logmul_sq_zero:Tendsto (fun x:ℝ=>x*log x^2) (𝓝[>] 0) (𝓝 0):=by
 have H:= (tendsto_log_mul_rpow_nhdsGT_zero (r:=1/2) (by norm_num)).pow 2
 have J:Tendsto (fun x:ℝ=>(log x*x^(1/2:ℝ))^2) (𝓝[>] 0) (𝓝 0):=by simpa using H
 apply J.congr'
 filter_upwards [self_mem_nhdsWithin] with x hx
 have X:0<x:=hx
 rw [mul_pow,←Real.sqrt_eq_rpow,Real.sq_sqrt X.le];ring
lemma ratio_bounds {x:ℝ}(hx:0<x)(h1:x<1): -1/(1-x)≤ratio x ∧ ratio x≤ -1:=by
  have P:0<1-x:=by linarith
  have H:=one_sub_inv_le_log_of_pos P
  have K:=log_le_sub_one_of_pos P
  unfold ratio
  constructor
  · apply (le_div_iff₀ hx).2
    have E: -1/(1-x)*x=1-(1-x)⁻¹:=by field_simp [P.ne'] <;>ring
    rwa [E]
  · exact (div_le_iff₀ hx).2 (by linarith)
lemma ratio_zero:Tendsto ratio (𝓝[>] 0) (𝓝 (-1)):=by
  have H:Tendsto (fun x:ℝ=> -1/(1-x)) (𝓝[>] 0) (𝓝 (-1)):=by
    have T: Tendsto ((fun _ : ℝ => (-1:ℝ)) / (fun x => 1-x)) (𝓝[>] 0) (𝓝 ((-1:ℝ)/1)) := (tendsto_const_nhds (x:=(-1:ℝ))).div one_sub_zero one_ne_zero
    change Tendsto ((fun _ : ℝ => (-1:ℝ)) / (fun x => 1-x)) _ _
    simpa only [div_one] using T
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' H tendsto_const_nhds
  · filter_upwards [self_mem_nhdsWithin,small_right] with x hx h1 using (ratio_bounds hx h1).1
  · filter_upwards [self_mem_nhdsWithin,small_right] with x hx h1 using (ratio_bounds hx h1).2
lemma ratio_log_zero:Tendsto (fun x:ℝ=>(1+ratio x)*log x) (𝓝[>] 0) (𝓝 0):=by
  have H:Tendsto (fun x:ℝ=> -(x*log x)/(1-x)) (𝓝[>] 0) (𝓝 0):=by
    have T:=logmul_zero.neg.div one_sub_zero one_ne_zero
    change Tendsto ((fun x:ℝ=> -(x*log x)) / (fun x=>1-x)) _ _
    simpa only [neg_zero,zero_div] using T
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds H
  · filter_upwards [self_mem_nhdsWithin,small_right] with x hx h1
    have E:0<x:=hx
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith [(ratio_bounds E h1).2]) (log_nonpos E.le h1.le)
  · filter_upwards [self_mem_nhdsWithin,small_right] with x hx h1
    have E:0<x:=hx
    have P:0<1-x:=by linarith
    have B: -x/(1-x)≤1+ratio x:=by
      have T: -x/(1-x)=1-1/(1-x):=by field_simp [P.ne'] <;>ring
      rw [T,sub_eq_add_neg];gcongr;simpa [neg_div] using (ratio_bounds E h1).1
    calc _≤(-x/(1-x))*log x:=mul_le_mul_of_nonpos_right B (log_nonpos E.le h1.le)
         _=_:=by ring
lemma P_zero:Tendsto P (𝓝[>] 0) (𝓝 0):=by
  have A:=logmul_zero.div one_sub_zero one_ne_zero
  have B:=logmul_sq_zero.div ((one_sub_zero.pow 2).const_mul (2:ℝ)) (by norm_num)
  have T:=(((id_zero.add A).mul ratio_zero).add B).add A
  have T':Tendsto (fun x:ℝ=>(x+x*log x/(1-x))*ratio x+x*log x^2/(2*(1-x)^2)+x*log x/(1-x)) (𝓝[>] 0) (𝓝 0):=by simpa [mul_comm] using T
  apply T'.congr'
  filter_upwards [self_mem_nhdsWithin,small_right] with x hx h1
  have E:0<x:=hx
  unfold P h ratio
  field_simp [E.ne',show 1-x≠0 by linarith] <;>ring
lemma P_one:Tendsto (fun x:ℝ=>P (1-x)) (𝓝[>] 0) (𝓝 (-1/2)):=by
  have T:=((ratio_log_zero.add ((one_sub_zero.mul (ratio_zero.pow 2)).div_const 2)).add (one_sub_zero.mul ratio_zero))
  have T':Tendsto (fun x:ℝ=>(1+ratio x)*log x+(1-x)*(ratio x)^2/2+(1-x)*ratio x) (𝓝[>] 0) (𝓝 (-1/2)):=by norm_num at T ⊢;exact T
  apply T'.congr'
  filter_upwards with x
  unfold P h ratio
  rw [sub_sub_cancel]
lemma within0:Tendsto (fun x:ℝ=>x) (𝓝[>] 0) (𝓝[Icc 0 1] (0:ℝ)):=by
  rw [tendsto_nhdsWithin_iff]
  exact ⟨id_zero,by filter_upwards [self_mem_nhdsWithin,small_right] with x hx h1;exact ⟨(show 0<x from hx).le,h1.le⟩⟩
lemma Li_at_one (s:ℕ):Li s 1=zeta s:=by simp [Li,zeta]
lemma L_zero:Tendsto L (𝓝[>] 0) (𝓝 0):=by
  have A:=((li_continuousAt 2 (x:=0) (by norm_num)).tendsto.mono_left nhdsWithin_le_nhds : Tendsto (Li 3) (𝓝[>] 0) (𝓝 (Li 3 0)))
  rw [li_zero] at A
  have B:=((d_cont_endpoint 2 (by norm_num)) (0:ℝ) (by norm_num)).tendsto.comp within0
  have E:D 2 0=1:=by rw [d_split 2 (by norm_num)];ring
  rw [E] at B
  have T:=A.sub (logmul_zero.mul B)
  have T':Tendsto (fun x:ℝ=>Li 3 x-(x*log x)*D 2 x) (𝓝[>] 0) (𝓝 0):=by simpa [Function.comp_def] using T
  apply T'.congr'
  filter_upwards [self_mem_nhdsWithin,small_right] with x hx h1
  have E:0<x:=hx
  unfold L
  rw [li_factor 2 (by rwa [abs_of_pos E])];ring
lemma L_one:Tendsto (fun x:ℝ=>L (1-x)) (𝓝[>] 0) (𝓝 (zeta 3)):=by
  have A:=((li_cont_closed 3 (by norm_num)) 1 (by norm_num)).tendsto.comp one_sub_within
  have B:=((li_cont_closed 2 (by norm_num)) 1 (by norm_num)).tendsto.comp one_sub_within
  rw [Li_at_one] at A B
  simpa [L,Function.comp_def] using A.sub (small_log.mul B)
lemma primitive_zero:Tendsto primitive (𝓝[>] 0) (𝓝 (-zeta 3/2)):=by
  change Tendsto (fun x=>(L x-L (1-x))/2+P x) _ _
  simpa using ((L_zero.sub L_one).div_const 2).add P_zero
lemma primitive_one:Tendsto (fun x:ℝ=>primitive (1-x)) (𝓝[>] 0) (𝓝 (zeta 3/2-1/2)):=by
  have T:=((L_one.sub L_zero).div_const 2).add P_one
  convert T using 1 <;> first | (funext x; simp [primitive,sub_sub_cancel]) | (norm_num <;> ring)

def extension (x:ℝ):ℝ:=if x=0 then -zeta 3/2 else if x=1 then zeta 3/2-1/2 else primitive x
lemma extension_eq {x:ℝ}(hx:0<x)(h1:x<1):extension x=primitive x:=by simp [extension,hx.ne',(ne_of_lt h1)]
lemma extension_jet {x:ℝ}(hx:0<x)(h1:x<1):HasDerivAt extension (density x) x:=by
  apply (actual_primitive hx h1).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hx h1] with y hy
  exact extension_eq hy.1 hy.2
lemma ext_cont:ContinuousOn extension (Icc 0 1):=by
  intro x hx
  rcases hx.1.eq_or_lt with E|E
  · subst x
    have T:Tendsto extension (𝓝[>] 0) (𝓝 (extension 0)):=by
      rw [show extension 0= -zeta 3/2 by simp [extension]]
      apply primitive_zero.congr'
      filter_upwards [self_mem_nhdsWithin,small_right] with y hy h1
      exact (extension_eq hy h1).symm
    change ContinuousWithinAt extension (Ioi 0) 0 at T
    apply T.insert.mono
    intro y hy;rcases hy.1.eq_or_lt with e|e
    · simp [←e]
    · exact mem_insert_of_mem _ e
  · rcases hx.2.eq_or_lt with J|J
    · subst x
      have V:Tendsto (fun x:ℝ=>1-x) (𝓝[<] 1) (𝓝[>] 0):=by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_,?_⟩
        · have C : ContinuousAt (fun x:ℝ=>1-x) (1:ℝ) := (show Continuous (fun x:ℝ=>1-x) by fun_prop).continuousAt
          simpa only [sub_self] using C.tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio (1:ℝ)))
        · filter_upwards [self_mem_nhdsWithin] with y hy;exact sub_pos.mpr (show y<1 from hy)
      have L:Tendsto primitive (𝓝[<] 1) (𝓝 (zeta 3/2-1/2)):=by simpa [Function.comp_def,sub_sub_cancel] using primitive_one.comp V
      have T:Tendsto extension (𝓝[<] 1) (𝓝 (extension 1)):=by
        rw [show extension 1=zeta 3/2-1/2 by norm_num [extension]]
        apply L.congr'
        filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Ioi_mem_nhds (show (0:ℝ)<1 by norm_num))] with y hy h0
        exact (extension_eq h0 hy).symm
      change ContinuousWithinAt extension (Iio 1) 1 at T
      apply T.insert.mono
      intro y hy;rcases hy.2.eq_or_lt with e|e
      · simp [e]
      · exact mem_insert_of_mem _ e
    · exact (extension_jet E J).continuousAt.continuousWithinAt

theorem actual_measured_I4:
 IntegrableOn density (Ioo (0:ℝ) 1) ∧ (∫ x in Ioo (0:ℝ) 1,48*density x)=48*zeta 3-24:=by
  have H:∀ x∈Ioo (0:ℝ) 1,HasDerivAt extension (density x) x:=fun x hx=>extension_jet hx.1 hx.2
  have I:=intervalIntegral.integrableOn_deriv_of_nonneg ext_cont H (fun x hx=>density_nonneg hx.1 hx.2)
  have J:IntervalIntegrable density volume 0 1:=(intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).2 I
  have E:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num: (0:ℝ)≤1) ext_cont H J
  rw [intervalIntegral.integral_of_le (by norm_num),integral_Ioc_eq_integral_Ioo] at E
  refine ⟨I.mono_set Ioo_subset_Ioc_self,?_⟩
  rw [integral_const_mul,E]
  norm_num [extension] <;>ring
#print axioms primitive_zero
#print axioms primitive_one
#print axioms actual_measured_I4
end AdS5CFT4.Protected.StrongI4
