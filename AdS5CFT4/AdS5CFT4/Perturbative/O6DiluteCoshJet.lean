import AdS5CFT4.Perturbative.O6DiluteSolution

/-! Actual hyperbolic energy expansion on the true compact rapidity
interval. Build a removable continuous quotient at zero from the
sinh derivative, then extract a uniform bounded real second jet. -/
noncomputable section
namespace AdS5CFT4.Perturbative.O6Dilute
open Real Set Filter
open scoped Topology
set_option backward.isDefEq.respectTransparency false

def sinhJet(t:ℝ):ℝ:=if t=0 then 1 else sinh t/t
def coshJet(t:ℝ):ℝ:=sinhJet (t/2)^2/2

theorem sinhJet_cont:ContinuousAt sinhJet 0:=by
  rw [continuousAt_iff_punctured_nhds]
  have D:HasDerivAt sinh 1 0:=by simpa using hasDerivAt_sinh 0
  have E:Tendsto (fun t:ℝ=>sinh t/t) (𝓝[≠] (0:ℝ)) (𝓝 1):=by
    simpa [smul_eq_mul,div_eq_mul_inv,mul_comm] using D.tendsto_slope_zero
  have H:Tendsto sinhJet (𝓝[≠] (0:ℝ)) (𝓝 1):=by
    apply E.congr'
    filter_upwards [self_mem_nhdsWithin (s:=({0}ᶜ:Set ℝ))] with t T
    simp [sinhJet,show t≠0 from T,Function.comp_def]
  simpa [sinhJet] using H

theorem coshJet_zero:coshJet 0=1/2:=by norm_num [coshJet,sinhJet]
theorem coshJet_cont:ContinuousAt coshJet 0:=by
  change Tendsto coshJet (𝓝 0) (𝓝 (coshJet 0))
  have U:Tendsto (fun t:ℝ=>t/2) (𝓝 0) (𝓝 0):=by
    simpa using (tendsto_id.div_const (2:ℝ) : Tendsto (fun t:ℝ=>t/2) (𝓝 0) (𝓝 (0/2)))
  have E:Tendsto (fun t:ℝ=>sinhJet (t/2)) (𝓝 0) (𝓝 (sinhJet 0)):=
    sinhJet_cont.tendsto.comp U
  rw [show sinhJet 0=1 by simp [sinhJet]] at E
  rw [coshJet_zero]
  change Tendsto (fun t:ℝ=>sinhJet (t/2)^2/2) (𝓝 0) (𝓝 (1/2))
  simpa only [one_pow] using (E.pow 2).div_const 2

theorem coshJet_exact {t:ℝ}(T:t≠0):coshJet t=(cosh t-1)/t^2:=by
  unfold coshJet sinhJet
  have N:t/2≠0:=div_ne_zero T (by norm_num)
  have D:cosh t=cosh (t/2)^2+sinh (t/2)^2:=by rw [←cosh_two_mul];congr 1;ring
  rw [if_neg N,D]
  field_simp [T,N]
  nlinarith [cosh_sq_sub_sinh_sq (t/2)]

def excessWeight(B:ℝ)(x:Domain):ℝ:=(cosh (B*(x:ℝ))-1)/B^2

theorem scaled_exact {B:ℝ}(P:B≠0)(x:Domain):
    excessWeight B x=(x:ℝ)^2*coshJet (B*(x:ℝ)):=by
  by_cases Z:(x:ℝ)=0
  · simp [excessWeight,Z]
  · rw [coshJet_exact (mul_ne_zero P Z)]
    unfold excessWeight
    field_simp [P,Z] <;>ring

theorem excess_point(x:Domain):
    Tendsto (fun B:ℝ=>excessWeight B x) (𝓝[>] 0) (𝓝 ((x:ℝ)^2/2)):=by
  have U:Tendsto (fun B:ℝ=>B*(x:ℝ)) (𝓝[>] 0) (𝓝 0):=by
    simpa using ((tendsto_id.mono_left nhdsWithin_le_nhds :Tendsto (fun B:ℝ=>B) (𝓝[>] 0) (𝓝 0)).mul_const (x:ℝ))
  have H:=(coshJet_cont.tendsto.comp U).const_mul ((x:ℝ)^2)
  rw [coshJet_zero] at H
  have V:Tendsto (fun B:ℝ=>(x:ℝ)^2*coshJet (B*(x:ℝ))) (𝓝[>] 0) (𝓝 ((x:ℝ)^2/2)):=by
    simpa [Function.comp_def,div_eq_mul_inv] using H
  apply V.congr'
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with B P
  exact (scaled_exact (ne_of_gt P) x).symm

theorem uniform_excess_bound:
    ∀ᶠ B:ℝ in 𝓝[>] 0, ∀x:Domain,|excessWeight B x|≤1:=by
  have A:∀ᶠ t:ℝ in 𝓝 0,|coshJet t|<1:=
    (coshJet_cont.abs.eventually_lt continuousAt_const (by rw [coshJet_zero];norm_num))
  rw [Metric.eventually_nhds_iff] at A
  obtain ⟨δ,D,Q⟩:=A
  have E:∀ᶠ B:ℝ in 𝓝[>] 0,dist B 0<δ:=
    (Metric.eventually_nhds_iff.mpr ⟨δ,D,fun _ H=>H⟩ :∀ᶠ B:ℝ in 𝓝 0,dist B 0<δ).filter_mono nhdsWithin_le_nhds
  filter_upwards [E,self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with B Z P x
  rw [scaled_exact (ne_of_gt P),abs_mul,abs_of_nonneg (sq_nonneg _)]
  have Q':|coshJet (B*(x:ℝ))|<1:=by
    apply Q
    rw [Real.dist_eq,sub_zero,abs_mul]
    have Z':|B|<δ:=by simpa [Real.dist_eq] using Z
    exact (mul_le_of_le_one_right (abs_nonneg B) (abs_domain x)).trans_lt Z'
  have L:(x:ℝ)^2≤1:=by
    rw [←sq_abs]
    simpa using pow_le_pow_left₀ (abs_nonneg _) (abs_domain x) 2
  exact (mul_le_of_le_one_right (sq_nonneg _) Q'.le).trans L

#print axioms coshJet_cont
#print axioms excess_point
#print axioms uniform_excess_bound
end AdS5CFT4.Perturbative.O6Dilute
