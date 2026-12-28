import AdS5CFT4.Gauge.STUCharged20Exterior
import AdS5CFT4.Gauge.RNScalarCompactC1
/-! Exact finite exterior logarithmic compact test, with a genuine
change of variables and ordinary continuity of a fixed compact
integral. Reuse only the prior generic C¹ trial geometry, not the
equal-charge physical action or its numerical BF coefficient. -/
noncomputable section
namespace AdS5CFT4.Gauge.STUCharged20
open Real MeasureTheory Set Filter
open AdS5CFT4.Moduli.STU AdS5CFT4.Gauge.STURCurrentIR AdS5CFT4.Gauge.RNScalar
open scoped Topology Interval

def transformed(Q:Charge)(h:ℝ)(i:Fin 3)(ε s:ℝ):ℝ:=
  let r:=zoom h |ε| 7 s
  7*(pExt Q h r*(bumpD s/7-bump s/2)^2+cExt Q h r i*(bump s)^2)

theorem actual_transformed {Q:Charge}{h ε:ℝ}(hp:0<h)(qp:∀i,0≤Q i)
    (ext:extremal Q h)(ep:0<ε)(i:Fin 3)(s:ℝ):
    let r:=zoom h ε 7 s
    exteriorRaw Q h i r (trialCore h ε 7 r) (trialCoreD h ε 7 r)*(7*(r-h))=
      transformed Q h i ε s:=by
  intro r
  have hr:h<r:=zoom_exterior ep 7 s
  have R:0<r-h:=sub_pos.mpr hr
  have SN:sqrt (r-h)≠0:=(sqrt_pos.mpr R).ne'
  rw [exterior_actual_form hp hr qp ext i]
  unfold transformed trialCore trialCoreD
  rw [abs_of_pos ep]
  have E:logCoord h ε 7 r=s:=coord_zoom ep (by norm_num) s
  rw [E]
  field_simp [R.ne',SN]
  rw [sq_sqrt R.le] <;>ring

def exteriorEnergy(Q:Charge)(h:ℝ)(i:Fin 3)(ε:ℝ):ℝ:=
  ∫r in zoom h ε 7 0..zoom h ε 7 1,
    exteriorRaw Q h i r (trialCore h ε 7 r) (trialCoreD h ε 7 r)

theorem actual_integral {Q:Charge}{h ε:ℝ}(hp:0<h)(qp:∀i,0≤Q i)
    (ext:extremal Q h)(ep:0<ε)(i:Fin 3):
    exteriorEnergy Q h i ε=∫s in (0:ℝ)..1,transformed Q h i ε s:=by
  have A:ContinuousOn (fun r=>exteriorRaw Q h i r (trialCore h ε 7 r) (trialCoreD h ε 7 r)) (Ioi h):=by
    have ⟨V,D⟩:=core_continuous (H:=h) (T:=7) ep
    have B:ContinuousOn (fun r:ℝ=>r-h) (Ioi h):=by fun_prop
    have P:ContinuousOn (pExt Q h) (Ioi h):=(pExt_continuous hp qp).mono (Ioi_subset_Ioi hp.le)
    have C:ContinuousOn (fun r=>cExt Q h r i) (Ioi h):=(cExt_continuous hp qp i).mono (Ioi_subset_Ioi hp.le)
    apply (((B.pow 2).mul P |>.mul (D.pow 2)).add (C.mul (V.pow 2))).congr
    intro r hr
    exact exterior_actual_form hp hr qp ext i _ _
  have J:ContinuousOn (fun s=>7*(zoom h ε 7 s-h)) (uIcc (0:ℝ) 1):=by unfold zoom;fun_prop
  have K:=A.mono (show (zoom h ε 7 '' uIcc (0:ℝ) 1)⊆Ioi h from by
    rintro _ ⟨s,hs,rfl⟩;exact zoom_exterior ep 7 s)
  have H:=intervalIntegral.integral_comp_mul_deriv' (a:=(0:ℝ)) (b:=1) (fun s _=>zoom_jet h ε 7 s) J K
  unfold exteriorEnergy
  rw [←H]
  apply intervalIntegral.integral_congr
  intro s hs
  exact actual_transformed hp qp ext ep i s

theorem transformed_continuous {Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i)(i:Fin 3):
    Continuous (Function.uncurry (transformed Q h i)):=by
  let R:=fun p:ℝ×ℝ=>zoom h |p.1| 7 p.2
  have A:Continuous R:=by unfold R zoom;fun_prop
  have RP(p:ℝ×ℝ):0<R p:=by unfold R zoom;positivity
  have B:Continuous (fun p:ℝ×ℝ=>pExt Q h (R p)):=continuousOn_univ.mp
    ((pExt_continuous hp qp).comp A.continuousOn (fun p _=>RP p))
  have C:Continuous (fun p:ℝ×ℝ=>cExt Q h (R p) i):=continuousOn_univ.mp
    ((cExt_continuous hp qp i).comp A.continuousOn (fun p _=>RP p))
  have E:Continuous (fun p:ℝ×ℝ=>bumpD p.2/7-bump p.2/2):=
    ((bumpD_cont.comp continuous_snd).div_const _).sub ((bump_cont.comp continuous_snd).div_const _)
  exact ((B.mul (E.pow 2)).add (C.mul ((bump_cont.comp continuous_snd).pow 2))).const_mul 7

theorem transformed_zero {Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i)(i:Fin 3)(s:ℝ):
    transformed Q h i 0 s=pExt Q h h*logEnergyDensity (effective Q h i+1/4) 7 s:=by
  unfold transformed zoom logEnergyDensity
  norm_num
  rw [horizon_cExt hp qp i];ring

theorem true_exterior_limit {Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i)(ext:extremal Q h)(i:Fin 3):
    Tendsto (exteriorEnergy Q h i) (𝓝[>] (0:ℝ))
      (𝓝 (pExt Q h h*((2/105)/7+(effective Q h i+1/4)*7/630))) :=by
  have C:=continuous_parametric_integral_of_continuous (μ:=volume) (transformed_continuous hp qp i)
    (isCompact_Icc (a:=(0:ℝ)) (b:=1))
  have I:Continuous (fun ε:ℝ=>∫s in (0:ℝ)..1,transformed Q h i ε s):=by
    have E:(fun ε:ℝ=>∫s in (0:ℝ)..1,transformed Q h i ε s)=
        fun ε:ℝ=>∫s:ℝ in Icc 0 1,transformed Q h i ε s:=by
      funext ε;rw [intervalIntegral.integral_of_le zero_le_one,integral_Icc_eq_integral_Ioc]
    rw [E];exact C
  have J:(∫s in (0:ℝ)..1,transformed Q h i 0 s)=
      pExt Q h h*((2/105)/7+(effective Q h i+1/4)*7/630):=by
    simp_rw [transformed_zero hp qp i]
    rw [intervalIntegral.integral_const_mul,actual_log_energy (by norm_num)]
  rw [←J]
  apply (I.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with ε (ep:0<ε)
  exact (actual_integral hp qp ext ep i).symm

def fullStatic(Q:Charge)(h:ℝ)(i:Fin 3)(f:ℝ→ℝ):ℝ:=
  ∫r:ℝ in Ioi h,exteriorRaw Q h i r (f r) (deriv f r)

theorem compact_energy {Q:Charge}{h ε:ℝ}(ep:0<ε)(i:Fin 3):
    fullStatic Q h i (compactTrial h ε 7)=exteriorEnergy Q h i ε:=by
  let A:=lo h ε 7
  let B:=hi h ε 7
  let K:=fun r=>exteriorRaw Q h i r (trialCore h ε 7 r) (trialCoreD h ε 7 r)
  have E:(fun r=>exteriorRaw Q h i r (compactTrial h ε 7 r) (deriv (compactTrial h ε 7) r))=
      (Icc A B).indicator K:=by
    funext r
    rw [(actual_compact_jet ep (by norm_num) r).deriv]
    unfold compactTrial compactSlope
    by_cases H:r∈Icc A B
    · rw [Set.indicator_of_mem H,Set.piecewise_eq_of_mem _ _ _ H,Set.piecewise_eq_of_mem _ _ _ H]
    · rw [Set.indicator_of_notMem H,Set.piecewise_eq_of_notMem _ _ _ H,Set.piecewise_eq_of_notMem _ _ _ H]
      simp [exteriorRaw]
  unfold fullStatic exteriorEnergy
  rw [E,integral_indicator measurableSet_Icc,Measure.restrict_restrict measurableSet_Icc]
  have F:Icc A B∩Ioi h=Icc A B:=inter_eq_left.mpr fun r hr=>(zoom_exterior ep 7 0).trans_le hr.1
  rw [F]
  change (∫r:ℝ in Icc A B,K r)=(∫r in A..B,K r)
  rw [intervalIntegral.integral_of_le (support_order ep (by norm_num)).le,integral_Icc_eq_integral_Ioc]

theorem actual_exterior_negative {Q:Charge}{h δ:ℝ}(hp:0<h)(qp:∀i,0≤Q i)
    (ext:extremal Q h)(δp:0<δ)(i:Fin 3)(BF:effective Q h i< -1/2):
    ∃f:ℝ→ℝ,ContDiff ℝ 1 f∧HasCompactSupport f∧tsupport f⊆Ioo h (h+δ)∧
      (∃r,0<f r)∧fullStatic Q h i f<0:=by
  have L:((2/105)/7+(effective Q h i+1/4)*7/630)<0:=by norm_num;linarith
  have N:∀ᶠ ε in 𝓝[>] (0:ℝ),exteriorEnergy Q h i ε<0:=
    (true_exterior_limit hp qp ext i).eventually (Iio_mem_nhds (mul_neg_of_pos_of_neg (positive_pExt hp hp qp) L))
  have V:∀ᶠ ε in 𝓝[>] (0:ℝ),ε<δ/exp 7:=
    nhdsWithin_le_nhds (Iio_mem_nhds (div_pos δp (exp_pos _)))
  have H:∀ᶠ ε in 𝓝[>] (0:ℝ),0<ε∧ε<δ/exp 7∧exteriorEnergy Q h i ε<0:=by
    filter_upwards [self_mem_nhdsWithin,V,N] with ε ep e n
    exact ⟨ep,e,n⟩
  obtain ⟨ε,ep,e,n⟩:=H.exists
  refine ⟨compactTrial h ε 7,genuine_C1_compact ep (by norm_num),actual_compact_support _ _ _,?_,
      ⟨_,compact_nonzero ep (by norm_num)⟩,?_⟩
  · have E:tsupport (compactTrial h ε 7)⊆Icc (lo h ε 7) (hi h ε 7):=closure_minimal compact_support_subset isClosed_Icc
    intro r hr
    have F:ε*exp 7<δ:=(lt_div_iff₀ (exp_pos _)).mp e
    have U:hi h ε 7<h+δ:=by unfold hi zoom;norm_num;linarith
    exact ⟨(zoom_exterior ep 7 0).trans_le (E hr).1,(E hr).2.trans_lt U⟩
  · rw [compact_energy ep i];exact n

theorem two_actual_negative_planes {Q:Charge}{h δ:ℝ}(hp:0<h)(qp:∀i,0≤Q i)
    (ext:extremal Q h)(δp:0<δ):
    ∃i j:Fin 3,i≠j∧∀k:Fin 3,k=i∨k=j→
      ∃f:ℝ→ℝ,ContDiff ℝ 1 f∧HasCompactSupport f∧tsupport f⊆Ioo h (h+δ)∧
        (∃r,0<f r)∧fullStatic Q h k f<0:=by
  obtain ⟨i,j,N,I,J⟩:=two_scalar_planes_BF hp qp ext
  refine ⟨i,j,N,?_⟩
  intro k H
  have K:effective Q h k< -1/2:=by
    rcases H with H|H
    · rw [H];exact I
    · rw [H];exact J
  exact actual_exterior_negative hp qp ext δp k K

#print axioms true_exterior_limit
#print axioms actual_exterior_negative
#print axioms two_actual_negative_planes
end AdS5CFT4.Gauge.STUCharged20
