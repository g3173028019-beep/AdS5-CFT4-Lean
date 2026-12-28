import AdS5CFT4.Moduli.D3MultiFluxLimits
import Mathlib.Analysis.SpecialFunctions.Sqrt
noncomputable section
namespace AdS5CFT4.Moduli.MulticenterADM
open Real Matrix Filter Finset Set Metric MeasureTheory
open AdS5CFT4.Moduli.Multi
open scoped BigOperators Topology
local instance : IsFiniteMeasure sphereMeasure:=inferInstanceAs (IsFiniteMeasure ((volume:Measure D3Transverse).toSphere))
abbrev Ix:=Fin 3⊕Fin 6
/-- Actual nine spatial Cartesian D3 metric, per translational
brane volume in asymptotic Einstein frame. -/
def spat(h:ℝ)(i j:Ix):ℝ:=if i=j then Sum.elim (fun _=> (sqrt h)⁻¹) (fun _=>sqrt h) i else 0
def mjet(h p:ℝ)(i j:Ix):ℝ:=if i=j then Sum.elim (fun _=>-p/(2*h*sqrt h)) (fun _=>p/(2*sqrt h)) i else 0
lemma actual_spatial_jet(H:ℝ→ℝ)(p:ℝ)(hp:0<H 0)(HD:HasDerivAt H p 0)(i j:Ix):
 HasDerivAt (fun t:ℝ=>spat (H t) i j) (mjet (H 0) p i j) 0:=by
 by_cases ij:i=j
 · subst j
   cases i with
   | inl i=>
     simp only [spat,mjet,if_pos rfl,Sum.elim_inl]
     apply ((HD.sqrt hp.ne').inv (sqrt_pos.mpr hp).ne').congr_deriv
     rw [sq_sqrt hp.le];ring <;>simp
   | inr i=>simpa [spat,mjet] using HD.sqrt hp.ne'
 · simpa [spat,mjet,ij] using (hasDerivAt_const (0:ℝ) (0:ℝ))
/-- Literal ADM surface divergence ∂j gij−∂i gjj. -/
def admDiv(h:ℝ)(p:Ix→ℝ)(i:Ix):ℝ:=∑j:Ix,(mjet h (p j) i j-mjet h (p i) j j)
def factor(h:ℝ):ℝ:=5/(2*sqrt h)-3/(2*h*sqrt h)
lemma actual_ADM_divergence(h:ℝ)(p:Ix→ℝ)(i:Fin 6):
 admDiv h p (Sum.inr i)= -factor h*p (Sum.inr i):=by
 unfold admDiv mjet factor
 simp [Fintype.sum_sum_type,sum_sub_distrib,Sum.elim_inl,Sum.elim_inr] <;>ring
lemma actual_normal_contraction(h:ℝ)(p:Ix→ℝ)(ω:FiveSphere):
 (∑i:Fin 6,ω.val i*admDiv h p (Sum.inr i))= -factor h*(∑i:Fin 6,ω.val i*p (Sum.inr i)):=by
 simp_rw [actual_ADM_divergence]
 rw [mul_sum]
 apply sum_congr rfl;intro i _;ring
def hFar {K:ℕ}(P:Fin K→D3Transverse)(Q:Fin K→ℝ)(e:ℝ)(ω:FiveSphere):ℝ:=1+∑i:Fin K,e^4*Q i/‖ω.val-e•P i‖^4
lemma actual_hFar {K:ℕ}(P:Fin K→D3Transverse)(Q:Fin K→ℝ){e:ℝ}(ep:0<e)
 (small:∀i:Fin K,e≤1/(2*(1+‖P i‖)))(ω:FiveSphere):
 multiWarp 1 P Q (e⁻¹•ω.val)=hFar P Q e ω:=by
 unfold multiWarp hFar
 congr 1
 apply sum_congr rfl;intro i _
 have W:0<‖ω.val-e•P i‖:=lt_of_lt_of_le (by norm_num:0<(1/2:ℝ)) (far_distance (P i) ep.le (small i) ω)
 rw [show e⁻¹•ω.val-P i=e⁻¹•(ω.val-e•P i) by rw [smul_sub,smul_smul,inv_mul_cancel₀ ep.ne',one_smul],norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ep)]
 field_simp [ep.ne',W.ne'] <;>ring
lemma hFar_ge {K:ℕ}(P:Fin K→D3Transverse)(Q:Fin K→ℝ)(qn:∀i,0≤Q i)(e:ℝ)(ω:FiveSphere):1≤hFar P Q e ω:=by
 unfold hFar
 have h4:0≤e^4:=by positivity
 exact le_add_of_nonneg_right (sum_nonneg fun i _=>div_nonneg (mul_nonneg h4 (qn i)) (by positivity))
lemma factor_bound {h:ℝ}(hp:1≤h):|factor h|≤4:=by
 have hpos:0<h:=lt_of_lt_of_le zero_lt_one hp
 have spos:=sqrt_pos.mpr hpos
 have a:1≤sqrt h:=Real.one_le_sqrt.mpr hp
 have b:1≤h*sqrt h:=by nlinarith [mul_nonneg (by linarith:0≤h-1) (by linarith:0≤sqrt h-1)]
 have A:0≤5/(2*sqrt h):=by positivity
 have B:0≤3/(2*h*sqrt h):=by positivity
 have C:5/(2*sqrt h)≤5/2:=div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
 have D:3/(2*h*sqrt h)≤3/2:=by
   rw [mul_assoc]
   exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
 unfold factor;exact abs_le.mpr ⟨by linarith,by linarith⟩
private theorem sum_lim {α:Type*}{l:Filter ℝ}(s:Finset α)(f:α→ℝ→ℝ)(g:α→ℝ)
 (h:∀a∈s,Tendsto (f a) l (𝓝 (g a))):Tendsto (fun e=>∑a∈s,f a e) l (𝓝 (∑a∈s,g a)):=by
 classical
 induction s using Finset.induction_on with
 | empty=>simp only [sum_empty];exact tendsto_const_nhds
 | @insert a s hs ih=>
   simp only [sum_insert hs]
   exact (h a (mem_insert_self _ _)).add (ih (fun b hb=>h b (mem_insert_of_mem hb)))
def farADM {K:ℕ}(P:Fin K→D3Transverse)(Q:Fin K→ℝ)(e:ℝ)(ω:FiveSphere):ℝ:=factor (hFar P Q e ω)*farNorm 1 P Q e ω
lemma actual_point_limit {K:ℕ}(P:Fin K→D3Transverse)(Q:Fin K→ℝ)(ω:FiveSphere):
 Tendsto (fun e:ℝ=>farADM P Q e ω) (𝓝[>]0) (𝓝 (∑i:Fin K,4*Q i)):=by
 have HC:ContinuousAt (fun e:ℝ=>hFar P Q e ω) 0:=by
   unfold hFar
   fun_prop (disch:=simp [norm_eq_of_mem_sphere])
 have H:Tendsto (fun e:ℝ=>hFar P Q e ω) (𝓝[>]0) (𝓝 (1:ℝ)):=by
   simpa [hFar] using HC.continuousWithinAt (s:=Ioi 0) |>.tendsto
 have FC:ContinuousAt factor 1:=by unfold factor;fun_prop (disch:=norm_num)
 have A:=FC.tendsto.comp H
 have B:=sum_lim (l:=𝓝[>] (0:ℝ)) univ (fun i e=>farCross 1 (Q i) (P i) e ω) (fun i=>4*Q i) (fun i _=>by simpa using far_cross_limit 1 (Q i) (P i) ω)
 have F1:factor 1=1:=by norm_num [factor]
 rw [F1] at A
 simpa [farADM,farNorm] using A.mul B
/-- Standard ADM surface prescription, actual radial derivative. -/
def admNumerator {K:ℕ}(P:Fin K→D3Transverse)(Q:Fin K→ℝ)(r:ℝ):ℝ:=
 ∫ω:FiveSphere,factor (multiWarp 1 P Q (r•ω.val))*(-r^5)*deriv (fun t:ℝ=>multiWarp 1 P Q (r•ω.val+t•ω.val)) 0 ∂sphereMeasure
lemma actual_far_read {K:ℕ}(P:Fin K→D3Transverse)(Q:Fin K→ℝ){e:ℝ}(ep:0<e)
 (small:∀i:Fin K,e≤1/(2*(1+‖P i‖))):admNumerator P Q e⁻¹=∫ω:FiveSphere,farADM P Q e ω ∂sphereMeasure:=by
 unfold admNumerator
 apply integral_congr_ae;filter_upwards [] with ω
 rw [actual_hFar P Q ep small ω]
 have reg(a:Fin K):e⁻¹•ω.val≠P a:=by simpa using far_actual_reg P ep small ω a
 rw [(actual_multidir 1 P Q (e⁻¹•ω.val) ω.val reg).deriv]
 unfold farADM farNorm
 rw [mul_assoc]
 congr 1
 rw [mul_sum]
 apply sum_congr rfl;intro a _
 rw [←far_flux_scaling 1 (Q a) (P a) ep ω,transverseDot_inner,transverseSq_norm,←pow_mul]
 unfold angularKernel;norm_num;ring
/-- Actual dominated limit at infinity for finite nonnegative source
charges and genuine spatial ADM factor. -/
theorem actual_ADM_limit {K:ℕ}(P:Fin K→D3Transverse)(Q:Fin K→ℝ)(qn:∀i,0≤Q i):
 Tendsto (fun e:ℝ=>admNumerator P Q e⁻¹) (𝓝[>]0) (𝓝 (4*π^3*(∑i:Fin K,Q i))) :=by
 have H:Tendsto (fun e:ℝ=>∫ω:FiveSphere,farADM P Q e ω ∂sphereMeasure) (𝓝[>]0) (𝓝 (∫_:FiveSphere,∑i:Fin K,4*Q i ∂sphereMeasure)):=by
   apply tendsto_integral_filter_of_dominated_convergence (fun _=>4*(∑i:Fin K,32*|4*Q i/1|))
   · exact Filter.Eventually.of_forall fun e=>by
      apply Measurable.aestronglyMeasurable
      unfold farADM factor hFar farNorm farCross angularKernel
      fun_prop
   · filter_upwards [self_mem_nhdsWithin,far_eventual P] with e ep he
     exact Filter.Eventually.of_forall fun ω=>by
       rw [Real.norm_eq_abs,farADM,abs_mul]
       exact mul_le_mul (factor_bound (hFar_ge P Q qn e ω)) (far_norm_bound 1 P Q ep he ω) (abs_nonneg _) (by norm_num)
   · exact integrable_const _
   · exact Filter.Eventually.of_forall (actual_point_limit P Q)
 rw [integral_const,smul_eq_mul,fiveSphere_area,←mul_sum] at H
 have eq:(fun e:ℝ=>∫ω:FiveSphere,farADM P Q e ω ∂sphereMeasure)=ᶠ[𝓝[>]0](fun e=>admNumerator P Q e⁻¹):=by
   filter_upwards [self_mem_nhdsWithin,far_eventual P] with e ep he
   exact (actual_far_read P Q ep he).symm
 convert H.congr' eq using 2
 ring
/-- Standard 16πG10 ADM density vs actual charge quantization. -/
def ADMmass {K:ℕ}(G:ℝ)(Q:Fin K→ℝ):ℝ:=4*π^3*(∑i:Fin K,Q i)/(16*π*G)
def T3(gs α:ℝ):ℝ:=1/((2*π)^3*gs*α^2)
theorem quantized_mass {K:ℕ}{gs α:ℝ}(gp:0<gs)(ap:0<α)(N:Fin K→ℕ):
 ADMmass (8*π^6*gs^2*α^4) (fun i=>d3Charge gs α (N i))=T3 gs α*(∑i:Fin K,(N i:ℝ)):=by
 unfold ADMmass d3Charge T3
 rw [←mul_sum]
 field_simp [gp.ne',ap.ne',pi_ne_zero] <;>ring
#print axioms actual_spatial_jet
#print axioms actual_ADM_divergence
#print axioms actual_hFar
#print axioms actual_far_read
#print axioms actual_ADM_limit
#print axioms quantized_mass
end AdS5CFT4.Moduli.MulticenterADM
