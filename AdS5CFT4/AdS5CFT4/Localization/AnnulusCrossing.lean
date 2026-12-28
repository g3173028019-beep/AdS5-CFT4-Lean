import AdS5CFT4.Localization.AnnulusCutoff
/-! # Gross--Ooguri area crossing in the literal concentric annulus family
The deep-turn logarithmic majorant method is common real analysis
to the earlier ThermalCrossing module; here the actual annulus
rationalized AnnulusLimits.residual is independent of the thermal metric.
Shallow turns give a negative 1/s divergence from the genuine
strip endpoint, and deep turns approach the two disks from above
by a logarithmically enhanced lower bound. Thus a true area crossing
exists, in addition to (not identified with) the maximal geometric
separation. Only the selected classical rotational saddle family
is compared; no all-surfaces minimizer or finite-coupling phase
transition is asserted.
-/
open Real Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.AnnulusCrossing
open AnnulusSaddle AnnulusLimits AnnulusCutoff
theorem log_majorant {s u:ℝ}(S:s∈Ioo (1/2:ℝ) 1)(U:u∈Icc (1/2:ℝ) s):
    (1-s^2)/(32*(1-u))≤AnnulusLimits.residual s u:=by
  have SS:s∈Ioo (0:ℝ) 1:=⟨by linarith [S.1],S.2⟩
  have UU:u∈Ioo (0:ℝ) 1:=⟨by linarith [U.1],U.2.trans_lt S.2⟩
  have P:=A_closed (Ioo_subset_Icc_self SS) UU
  have Q:=B_closed (Ioo_subset_Icc_self SS) UU
  have δ:0 < 1-s^2:=sub_pos.mpr (pow_lt_one₀ SS.1.le SS.2 (by decide))
  have BA:B s u≤A s u:=by linarith [identity s u,mul_nonneg δ.le (pow_nonneg UU.1.le 4)]
  have M:sqrt (B s u)*(sqrt (A s u)+sqrt (B s u))≤2*A s u:=by
    have T:=sqrt_le_sqrt BA
    have E:=mul_le_mul_of_nonneg_right T (sqrt_nonneg (A s u))
    rw [←sq,sq_sqrt P.le] at E
    nlinarith [E,sq_sqrt Q.le,BA]
  have Z:s*u∈Icc (0:ℝ) 1:=⟨mul_nonneg SS.1.le UU.1.le,(mul_le_of_le_one_left UU.1.le SS.2.le).trans UU.2.le⟩
  have J:A s u≤4*(1-u):=by
    unfold A
    have K:1-s*u≤2*(1-u):=by nlinarith [mul_nonneg (sub_nonneg.mpr U.2) UU.1.le,sq_nonneg (1-u)]
    have L:1+s*u≤2:=by linarith [Z.2]
    have T:=mul_le_mul K L (by linarith [Z.1]) (by linarith [UU.2])
    nlinarith
  have H:(1:ℝ)/4≤u^2:=by nlinarith [sq_nonneg (u-1/2),U.1]
  unfold AnnulusLimits.residual
  apply (div_le_div_iff₀ (mul_pos (by norm_num : (0:ℝ)<32) (sub_pos.mpr UU.2)) (mul_pos (sqrt_pos.2 Q) (add_pos (sqrt_pos.2 P) (sqrt_pos.2 Q)))).2
  have D:sqrt (B s u)*(sqrt (A s u)+sqrt (B s u))≤u^2*(32*(1-u)):=by
    nlinarith [M,J,mul_nonneg (sub_nonneg.mpr H) (sub_nonneg.mpr UU.2.le)]
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left D δ.le
theorem log_band {s:ℝ}(S:s∈Ioo (1/2:ℝ) 1):
    (∫u in (1/2:ℝ)..s,1/(1-u))=log (1/2)-log (1-s):=by
  have C:ContinuousOn (fun u:ℝ ↦ -log (1-u)) (Icc (1/2) s):=by
    apply ContinuousOn.neg;apply ContinuousOn.log (by fun_prop)
    exact fun u U ↦(sub_pos.mpr (U.2.trans_lt S.2)).ne'
  have D(u:ℝ)(U:u∈Ioo (1/2) s):HasDerivAt (fun u:ℝ ↦ -log (1-u)) (1/(1-u)) u:=by
    have H:=(((hasDerivAt_id' u).const_sub (1:ℝ)).log (sub_pos.mpr (U.2.trans S.2)).ne').neg
    convert H using 1 <;>ring
  have J:ContinuousOn (fun u:ℝ ↦1/(1-u)) (uIcc (1/2) s):=by
    rw [uIcc_of_le S.1.le]
    exact continuousOn_const.div (continuousOn_const.sub continuousOn_id) (fun u U ↦(sub_pos.mpr (U.2.trans_lt S.2)).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le S.1.le C D J.intervalIntegrable]
  rw [show (1-(1/2):ℝ)=1/2 by norm_num];ring
theorem log_lower {s:ℝ}(S:s∈Ioo (1/2:ℝ) 1):
    (1-s^2)/32*(log (1/2)-log (1-s))≤∫u in Ioo (0:ℝ) 1,AnnulusLimits.residual s u:=by
  have SS:s∈Icc (0:ℝ) 1:=⟨by linarith [S.1],S.2.le⟩
  have G:IntegrableOn (AnnulusLimits.residual s) (Ioo (0:ℝ) 1):=residual_i SS
  have subset:Ioo ((1:ℝ)/2) s⊆Ioo 0 1:=Ioo_subset_Ioo (by norm_num) S.2.le
  have J:IntervalIntegrable (AnnulusLimits.residual s) volume (1/2) s:=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le S.1.le).2 (G.mono_set subset)
  have K:ContinuousOn (fun u:ℝ ↦(1-s^2)/32*(1/(1-u))) (uIcc (1/2) s):=by
    rw [uIcc_of_le S.1.le]
    exact continuousOn_const.mul (continuousOn_const.div (continuousOn_const.sub continuousOn_id)
      (fun u U ↦(sub_pos.mpr (U.2.trans_lt S.2)).ne'))
  have H:=intervalIntegral.integral_mono_on S.1.le K.intervalIntegrable J
    (fun u U ↦(show (1-s^2)/32*(1/(1-u))=(1-s^2)/(32*(1-u)) by rw [div_mul_div_comm,mul_one]).le.trans (log_majorant S U))
  rw [intervalIntegral.integral_const_mul,log_band S,intervalIntegral.integral_of_le S.1.le,integral_Ioc_eq_integral_Ioo] at H
  apply H.trans
  apply setIntegral_mono_set G _ subset.eventuallySubset
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with u U using (residual_bound SS U).1
theorem shallow : ∀ᶠs:ℝ in 𝓝[>] 0,halfArea s < -1:=by
  have near:∀ᶠs:ℝ in 𝓝[>] 0,s∈Ioo 0 1:=by
    filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds (show (0:ℝ)<1 by norm_num)).filter_mono nhdsWithin_le_nhds]
      with s A B using ⟨A,B⟩
  have hsub:𝓝[>] (0:ℝ)≤𝓝[Icc 0 1] 0:=nhdsWithin_le_iff.mpr (near.mono (fun _ H ↦Ioo_subset_Icc_self H))
  have L:=(ren_cont 0 (by norm_num)).tendsto.mono_left hsub
  rw [ren_zero] at L
  have H:=L.add (tendsto_id.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ))))
  have P: -VacuumStripMath.widthConstant+(0:ℝ)<0:=by linarith [VacuumStripMath.widthConstant_pos]
  filter_upwards [H.eventually (gt_mem_nhds P),near] with s A S
  unfold halfArea;rw [div_lt_iff₀ S.1];change ren s+s<0 at A;linarith
theorem deep : ∀ᶠs:ℝ in 𝓝[<] 1, -1 < halfArea s:=by
  have T:Tendsto (fun s:ℝ ↦1-s) (𝓝[<] 1) (𝓝[>] 0):=by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have C:ContinuousAt (fun s:ℝ ↦1-s) 1:=by fun_prop
      simpa using C.tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio 1))
    · filter_upwards [self_mem_nhdsWithin] with s S using sub_pos.mpr (show s<1 from S)
  have L:=Real.tendsto_log_nhdsGT_zero.comp T
  filter_upwards [L.eventually (eventually_lt_atBot (log (1/2)-32)),self_mem_nhdsWithin,
      (eventually_gt_nhds (show (1/2:ℝ)<1 by norm_num)).filter_mono nhdsWithin_le_nhds] with s A S H
  change log (1-s)<log (1/2)-32 at A
  have SS:s∈Ioo (0:ℝ) 1:=⟨by linarith,S⟩
  have B:=log_lower (show s∈Ioo (1/2:ℝ) 1 from ⟨H,S⟩)
  have D:0<1-s^2:=sub_pos.mpr (pow_lt_one₀ SS.1.le SS.2 (by decide))
  have E:1-s≤1-s^2:=by nlinarith [mul_nonneg SS.1.le (sub_nonneg.mpr SS.2.le)]
  have K:1-s<∫u in Ioo (0:ℝ) 1,AnnulusLimits.residual s u:=by
    nlinarith only [E,B,mul_pos D (show 0<log (1/2)-log (1-s)-32 by linarith)]
  unfold halfArea ren
  rw [lt_div_iff₀ SS.1];linarith
theorem crossing:∃s:ℝ,s∈Ioo (0:ℝ) 1 ∧ 0 < halfSpan s ∧ halfArea s= -1:=by
  have A:∀ᶠa:ℝ in 𝓝[>] 0,(0 < a ∧ a < 1/2) ∧ halfArea a < -1:=by
    filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds (show (0:ℝ)<1/2 by norm_num)).filter_mono nhdsWithin_le_nhds,shallow]
      with a A P H using ⟨⟨A,P⟩,H⟩
  have B:∀ᶠb:ℝ in 𝓝[<] 1,(b < 1 ∧ 1/2 < b) ∧ -1 < halfArea b:=by
    filter_upwards [self_mem_nhdsWithin,(eventually_gt_nhds (show (1/2:ℝ)<1 by norm_num)).filter_mono nhdsWithin_le_nhds,deep]
      with b B P H using ⟨⟨B,P⟩,H⟩
  obtain ⟨a,⟨A,P⟩,EA⟩:=A.exists
  obtain ⟨b,⟨B,Q⟩,EB⟩:=B.exists
  have C:ContinuousOn halfArea (Icc a b):=halfArea_cont.mono (Icc_subset_Ioo A B)
  obtain ⟨s,S,E⟩:=intermediate_value_Icc (P.trans Q).le C (show (-1:ℝ)∈Icc (halfArea a) (halfArea b) from ⟨EA.le,EB.le⟩)
  have H:s∈Ioo (0:ℝ) 1:=⟨A.trans_le S.1,S.2.trans_lt B⟩
  exact ⟨s,H,span_positive H,E⟩
theorem actual_crossing:∃s:ℝ,s∈Ioo (0:ℝ) 1 ∧ 0 < halfSpan s ∧
    Tendsto (fun e ↦2*localCutoff s e-2*diskCut e) (𝓝[>] (0:ℝ)) (𝓝 0):=by
  obtain ⟨s,S,P,E⟩:=crossing
  refine ⟨s,S,P,?_⟩
  have H:=((local_limit S).const_mul 2).sub (disk_limit.const_mul 2)
  rw [E,sub_self] at H;exact H
#print axioms crossing
#print axioms actual_crossing
end AdS5CFT4.Localization.AnnulusCrossing
