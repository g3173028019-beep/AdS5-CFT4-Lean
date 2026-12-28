import AdS5CFT4.Perturbative.FiniteMagnonEdgeLimits

/-! Finite travelling magnon true integrated first correction. The
unweighted boundary singularity changes the pointwise answer by
a finite coefficient. This combination keeps the actual finite angle. -/
noncomputable section
namespace AdS5CFT4.Perturbative.FiniteMagnonEdge
open Real Set Filter MeasureTheory
open scoped Topology Interval

theorem smallTerm_integral_limit {c:ℝ}(C:0<c)(D:c<1):
    Tendsto (fun a=>∫ θ in (0:ℝ)..(Real.pi/2),smallTerm c a (w c θ))
      rightZero (𝓝 0):=by
  have P:0 ≤ Real.pi/2:=by positivity
  have M:Tendsto (fun a:ℝ=>c*sqrt a*(Real.pi/2)) rightZero (𝓝 0):=by
    have H:ContinuousAt (fun a:ℝ=>c*sqrt a*(Real.pi/2)) 0:=by fun_prop
    simpa using H.tendsto.mono_left (show rightZero ≤ 𝓝 (0:ℝ) from nhdsWithin_le_nhds)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds M ?_ ?_
  · exact Eventually.of_forall (fun _=>norm_nonneg _)
  · filter_upwards [right_small] with a A
    have E:=intervalIntegral.norm_integral_le_of_norm_le_const
      (a:=0) (b:=Real.pi/2) (f:=fun θ=>smallTerm c a (w c θ)) (C:=c*sqrt a)
      (fun θ Θ=>by
        rw [uIoc_of_le P] at Θ
        exact (show ‖smallTerm c a (w c θ)‖ ≤ c*sqrt a from
          smallTerm_bound A.1 A.2 C (w_range C D ⟨Θ.1.le,Θ.2⟩).1))
    simpa [abs_of_nonneg P] using E

theorem combo_integral_split {v a:ℝ}(V:0<v)(U:v<1)(A:0<a)(B:a<1):
    let c:=1-v^2
    (∫ θ in (0:ℝ)..(Real.pi/2),comboJet v a (w c θ))=
      -(∫ θ in (0:ℝ)..(Real.pi/2),regular a (w c θ))+
      c/(1+sqrt (1-a))*curvedMass a c+
      (∫ θ in (0:ℝ)..(Real.pi/2),smallTerm c a (w c θ)):=by
  dsimp only
  let c:=1-v^2
  have C:0<c:=by dsimp [c];nlinarith
  have D:c<1:=by dsimp [c];nlinarith
  have P:0 ≤ Real.pi/2:=by positivity
  have W:Continuous (w c):=by unfold w;fun_prop
  have ZC:Continuous (fun θ:ℝ=>Z a (w c θ)):= (show Continuous (Z a) by unfold Z;fun_prop).comp W
  have ZB:∀ θ∈Icc (0:ℝ) (Real.pi/2),Z a (w c θ)+w c θ≠0:=by
    intro θ Θ
    obtain ⟨X,Y⟩:=w_range C D Θ
    linarith [Z_pos A B (w c θ)]
  have RC:ContinuousOn (fun θ=>regular a (w c θ)) (Icc (0:ℝ) (Real.pi/2)):=
    (W.pow 2).continuousOn.div ((ZC.add W).continuousOn) ZB
  have KC:ContinuousOn (fun θ=>curved a (w c θ)) (Icc (0:ℝ) (Real.pi/2)):=by
    unfold curved
    refine (continuous_const.mul (continuous_const.sub (W.pow 2))).continuousOn.div
      (ZC.mul ((ZC.add W).pow 2)).continuousOn ?_
    intro θ Θ
    exact mul_ne_zero (Z_pos A B _).ne' (pow_ne_zero 2 (ZB θ Θ))
  have SC:ContinuousOn (fun θ=>smallTerm c a (w c θ)) (Icc (0:ℝ) (Real.pi/2)):=by
    unfold smallTerm
    exact continuousOn_const.div ((continuous_const.mul (ZC.add W)).continuousOn)
      (fun θ Θ=>mul_ne_zero (show 1+sqrt (1-a)≠0 by positivity) (ZB θ Θ))
  have RI:IntervalIntegrable (fun θ=>regular a (w c θ)) volume 0 (Real.pi/2):=RC.intervalIntegrable_of_Icc P
  have KI:IntervalIntegrable (fun θ=>curved a (w c θ)) volume 0 (Real.pi/2):=KC.intervalIntegrable_of_Icc P
  have SI:IntervalIntegrable (fun θ=>smallTerm c a (w c θ)) volume 0 (Real.pi/2):=SC.intervalIntegrable_of_Icc P
  change (∫ θ in (0:ℝ)..(Real.pi/2),comboJet v a (w c θ))=_
  have H:(∫ θ in (0:ℝ)..(Real.pi/2),comboJet v a (w c θ))=
      ∫ θ in (0:ℝ)..(Real.pi/2),-regular a (w c θ)+c/(1+sqrt (1-a))*curved a (w c θ)+smallTerm c a (w c θ):=by
    apply intervalIntegral.integral_congr
    intro θ Θ
    rw [uIcc_of_le P] at Θ
    obtain ⟨X,Y⟩:=local_w_bound C D Θ
    change comboJet v a (w c θ)=_
    dsimp only
    simpa [regular,smallTerm,c,neg_div] using boundary_identity v a (w c θ) A B X Y
  have RN:IntervalIntegrable (fun θ=> -regular a (w c θ)) volume 0 (Real.pi/2):=RI.neg
  have K0:IntervalIntegrable (fun θ=>c/(1+sqrt (1-a))*curved a (w c θ)) volume 0 (Real.pi/2):=KI.const_mul _
  have R0:IntervalIntegrable (fun θ=> -regular a (w c θ)+c/(1+sqrt (1-a))*curved a (w c θ)) volume 0 (Real.pi/2):=RN.add K0
  rw [H,intervalIntegral.integral_add R0 SI,
    intervalIntegral.integral_add RN K0,
    intervalIntegral.integral_neg,intervalIntegral.integral_const_mul]
  rfl

theorem actual_combo_first_order {v:ℝ}(V:0<v)(U:v<1):
    let c:=1-v^2
    Tendsto (fun a=>∫ θ in (0:ℝ)..(Real.pi/2),comboJet v a (w c θ))
      rightZero (𝓝 (-sqrt c/4)):=by
  dsimp only
  let c:=1-v^2
  have C:0<c:=by dsimp [c];nlinarith
  have D:c<1:=by dsimp [c];nlinarith
  have T:Tendsto (fun a:ℝ=>c/(1+sqrt (1-a))) rightZero (𝓝 (c/2)):=by
    have H:ContinuousAt (fun a:ℝ=>c/(1+sqrt (1-a))) 0:=by
      have D:Continuous (fun a:ℝ=>1+sqrt (1-a)):=by fun_prop
      exact continuousAt_const.div D.continuousAt (show (1+sqrt (1-0):ℝ)≠0 by norm_num)
    simpa [show (1:ℝ)+1=2 by norm_num] using H.tendsto.mono_left (show rightZero ≤ 𝓝 (0:ℝ) from nhdsWithin_le_nhds)
  have E:=((regular_integral_limit C D).neg.add (T.mul (curved_mass_limit C D))).add
    (smallTerm_integral_limit C D)
  have F:-(sqrt c/2)+(c/2)*(1/(2*sqrt c))+0= -sqrt c/4:=by
    have H:sqrt c≠0:=sqrt_ne_zero'.mpr C
    field_simp [H]
    nlinarith only [sq_sqrt C.le]
  rw [F] at E
  refine E.congr' ?_
  filter_upwards [right_small] with a A
  exact (combo_integral_split V U A.1 A.2).symm

#print axioms actual_combo_first_order
end AdS5CFT4.Perturbative.FiniteMagnonEdge
