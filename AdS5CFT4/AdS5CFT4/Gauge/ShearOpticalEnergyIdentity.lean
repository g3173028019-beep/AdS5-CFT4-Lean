import AdS5CFT4.Gauge.ShearOpticalEnergyBounds
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.OpenPos
/-! # Upper half-plane stability for the actual neutral tensor potential.
Physical normalizable UV and damped future-ingressing falloffs give
vanishing endpoint canonical work and finite positive optical energy.
The complex energy identity forbids a nonzero mode for Im ω>0, with
both the oscillatory and purely imaginary cases proved, not a QNM count. -/
noncomputable section
namespace AdS5CFT4.Gauge.ShearSpectral.Stability
open Complex Real Set Filter MeasureTheory
open scoped Topology ComplexConjugate
def work {ω:ℂ} (M:Mode ω) (x:ℝ):ℂ:=if 0<x then conj (M.ψ x)*M.p x else 0
def density {ω:ℂ} (M:Mode ω) (x:ℝ):ℂ:=(normMom M x:ℂ)+(normPot M x:ℂ)-ω^2*(normField M x:ℂ)
theorem work_bound {ω:ℂ} (M:Mode ω) {x:ℝ} (h:0<x):
    ‖work M x‖≤(normField M x+normMom M x)/2:=by
  rw [work,if_pos h,norm_mul,Complex.norm_conj]
  unfold normField normMom;nlinarith [sq_nonneg (‖M.ψ x‖-‖M.p x‖)]
theorem work_zero {ω:ℂ} (M:Mode ω):work M 0=0:=by simp [work]
theorem work_UV {ω:ℂ} (M:Mode ω):ContinuousWithinAt (work M) (Ici (0:ℝ)) 0:=by
  obtain ⟨C,δ,c,p,δb,H⟩:=M.uv
  change Tendsto (work M) (𝓝[≥] (0:ℝ)) (𝓝 (work M 0))
  rw [work_zero]
  have T:ContinuousAt (fun x:ℝ=>C*(x^5+x^3)/2) 0:=by fun_prop
  have z:(fun x:ℝ=>C*(x^5+x^3)/2) 0=0:=by simp
  have A:Tendsto (fun x:ℝ=>C*(x^5+x^3)/2) (𝓝[≥] (0:ℝ)) (𝓝 0):=by
    simpa only [z] using T.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ici (0:ℝ)))
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simp only [sub_zero]
  apply squeeze_zero' _ _ A
  · exact Eventually.of_forall fun x=>norm_nonneg _
  · filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Iio_mem_nhds p)] with x hx hxδ
    by_cases y:0<x
    · have E:=H x ⟨y,hxδ⟩
      exact (work_bound M y).trans (by unfold normField normMom;linarith [E.1,E.2])
    · have e:x=0:=le_antisymm (le_of_not_gt y) hx
      subst x;simp [work_zero]
theorem work_IR {ω:ℂ} (h:0<ω.im) (M:Mode ω):Tendsto (work M) atTop (𝓝 0):=by
  obtain ⟨C,R,c,r,H⟩:=M.ir
  have T:=tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_mul_const (show 0<2*ω.im by positivity))
  have A:Tendsto (fun x:ℝ=>C*Real.exp (-2*ω.im*x)) atTop (𝓝 0):=by
    simpa [Function.comp_def,neg_mul,mul_assoc,mul_comm,mul_left_comm] using T.const_mul C
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simp only [sub_zero]
  apply squeeze_zero' _ _ A
  · exact Eventually.of_forall fun x=>norm_nonneg _
  · filter_upwards [eventually_gt_atTop R] with x hx
    have p:0<x:=by linarith
    have E:=H x hx
    exact (work_bound M p).trans (by unfold normField normMom;linarith [E.1,E.2])
theorem work_d {ω:ℂ} (M:Mode ω) {x:ℝ} (h:0<x):HasDerivAt (work M) (density M x) x:=by
  obtain ⟨D,P⟩:=M.equation x h
  have C:HasDerivAt (fun t=>conj (M.ψ t)) (conj (M.p x)) x:=conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x D
  have E:HasDerivAt (fun t=>conj (M.ψ t)*M.p t) (density M x) x:=by
    apply (C.mul P).congr_deriv
    have a:conj (M.p x)*M.p x=(normMom M x:ℂ):=by
      rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq];rfl
    have b:conj (M.ψ x)*M.ψ x=(normField M x:ℂ):=by
      rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq];rfl
    calc conj (M.p x)*M.p x+conj (M.ψ x)*(((V x:ℂ)-ω^2)*M.ψ x)=
        conj (M.p x)*M.p x+((V x:ℂ)-ω^2)*(conj (M.ψ x)*M.ψ x):=by ring
      _=_:=by rw [a,b];unfold density normPot;push_cast;ring
  apply E.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds h] with t ht
  exact if_pos ht
theorem density_integrable {ω:ℂ} (h:0<ω.im) (M:Mode ω):IntegrableOn (density M) (Ioi (0:ℝ)):=by
  obtain ⟨F,P,V⟩:=energy_integrable h M
  exact (P.ofReal.add V.ofReal).sub (F.ofReal.const_mul (ω^2))
attribute [local irreducible] normField normMom normPot
theorem density_integral_zero {ω:ℂ} (h:0<ω.im) (M:Mode ω):
    (∫x in Ioi (0:ℝ),density M x)=0:=by
  have E:(∫x in Ioi (0:ℝ),density M x)=0-work M 0:=
    integral_Ioi_of_hasDerivAt_of_tendsto (f:=work M) (f':=density M) (a:=0) (m:=0)
      (work_UV M) (fun x hx=>work_d M hx) (density_integrable h M) (work_IR h M)
  simpa only [work_zero,sub_zero] using E
theorem energy_identity {ω:ℂ} (h:0<ω.im) (M:Mode ω):
    ((∫x in Ioi (0:ℝ),normMom M x:ℝ):ℂ)+((∫x in Ioi (0:ℝ),normPot M x:ℝ):ℂ)=ω^2*((∫x in Ioi (0:ℝ),normField M x:ℝ):ℂ):=by
  let μ:=volume.restrict (Ioi (0:ℝ))
  obtain ⟨F,P,V⟩:=energy_integrable h M
  have Fc:Integrable (fun x:ℝ=>(normField M x:ℂ)) μ:=F.ofReal
  have Pc:Integrable (fun x:ℝ=>(normMom M x:ℂ)) μ:=P.ofReal
  have Vc:Integrable (fun x:ℝ=>(normPot M x:ℂ)) μ:=V.ofReal
  have E: (∫x,(normMom M x:ℂ)+(normPot M x:ℂ)-ω^2*(normField M x:ℂ) ∂μ)=0:=density_integral_zero h M
  have e1:(∫x,(normMom M x:ℂ)+(normPot M x:ℂ)-ω^2*(normField M x:ℂ) ∂μ)=
      (∫x,(normMom M x:ℂ)+(normPot M x:ℂ) ∂μ)-(∫x,ω^2*(normField M x:ℂ) ∂μ):=integral_sub (Pc.add Vc) (Fc.const_mul (ω^2))
  have e2:(∫x,(normMom M x:ℂ)+(normPot M x:ℂ) ∂μ)=(∫x,(normMom M x:ℂ) ∂μ)+(∫x,(normPot M x:ℂ) ∂μ):=integral_add Pc Vc
  have e3:(∫x,ω^2*(normField M x:ℂ) ∂μ)=ω^2*(∫x,(normField M x:ℂ) ∂μ):=integral_const_mul _ _
  rw [e1,e2,e3] at E
  simp only [integral_complex_ofReal] at E
  exact sub_eq_zero.mp E
theorem energy_nonneg {ω:ℂ} (M:Mode ω):
    0≤(∫x in Ioi (0:ℝ),normField M x) ∧
    0≤(∫x in Ioi (0:ℝ),normMom M x) ∧
    0≤(∫x in Ioi (0:ℝ),normPot M x):=by
  refine ⟨integral_nonneg (fun x=>by unfold normField;positivity),integral_nonneg (fun x=>by unfold normMom;positivity),?_⟩
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  unfold normPot normField
  exact mul_nonneg (potential_nonneg hx) (sq_nonneg _)
theorem no_upper_halfplane {ω:ℂ} (h:0<ω.im) (M:Mode ω):∀x>0,M.ψ x=0 ∧ M.p x=0:=by
  obtain ⟨F,P,V⟩:=energy_nonneg M
  have E:=energy_identity h M
  let N:ℝ:=∫x in Ioi (0:ℝ),normField M x
  have NZ:N=0:=by
    by_contra n
    have np:0<N:=lt_of_le_of_ne F (fun e=>n e.symm)
    have ei:=congrArg Complex.im E
    simp only [pow_two,Complex.add_im,Complex.ofReal_im,Complex.ofReal_re,Complex.mul_im,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_add,add_zero,mul_zero] at ei
    have ei0:0=(ω.re*ω.im+ω.im*ω.re)*N:=ei
    have Z:ω.re=0:=by
      by_contra z
      have A:ω.re*(2*ω.im*N)≠0:=mul_ne_zero z (mul_ne_zero (mul_ne_zero (by norm_num) h.ne') np.ne')
      apply A;linear_combination -ei0
    have er:=congrArg Complex.re E
    simp [pow_two,Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.mul_im,Complex.ofReal_im,Z] at er
    change _= -(ω.im*ω.im*N) at er
    nlinarith [mul_pos (mul_pos h h) np]
  have E0:∫x in Ioi (0:ℝ),normField M x=0:=NZ
  have I:Integrable (normField M) (volume.restrict (Ioi (0:ℝ))):=(energy_integrable h M).1
  have nn:0≤ᵐ[volume.restrict (Ioi (0:ℝ))] normField M:=Eventually.of_forall fun x=>by unfold normField;positivity
  have J:normField M=ᵐ[volume.restrict (Ioi (0:ℝ))] 0:=(integral_eq_zero_iff_of_nonneg_ae nn I).mp E0
  have W:=Measure.eqOn_open_of_ae_eq (μ:=volume) J isOpen_Ioi (energy_cont M).1 continuousOn_const
  have ψ0:∀x>0,M.ψ x=0:=by
    intro x hx
    have e:‖M.ψ x‖^2=0:=by have q:=W hx;change normField M x=0 at q;unfold normField at q;exact q
    exact norm_eq_zero.mp (mul_self_eq_zero.mp (by simpa [pow_two] using e))
  intro x hx
  refine ⟨ψ0 x hx,?_⟩
  have d:HasDerivAt M.ψ 0 x:= (hasDerivAt_const x (0:ℂ)).congr_of_eventuallyEq (by
    filter_upwards [Ioi_mem_nhds hx] with t ht;exact ψ0 t ht)
  exact (M.equation x hx).1.unique d
#print axioms energy_identity
#print axioms no_upper_halfplane
end AdS5CFT4.Gauge.ShearSpectral.Stability

