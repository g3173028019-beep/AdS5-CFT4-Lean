import AdS5CFT4.Perturbative.BESCuspCouplingFrozenRHS

/-! True Hilbert derivative of the frozen physical source. The interval
mean-value control on each spectral coordinate comes from the original
kernel derivative, and the square majorant is the actual second thermal
moment. No use of a bounded-operator derivative of the bare BCF kernel. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BES.Cusp
open Real MeasureTheory Set Filter
open scoped Topology BoundedContinuousFunction
set_option backward.isDefEq.respectTransparency false

def frozenSlope(g h:ℝ)(b:B)(t:ℝ):ℝ:=h⁻¹*(frozenSource (g+h) b t-frozenSource g b t)
def frozenSlopeH(g h:ℝ)(b:B):H:=h⁻¹•(frozenH (g+h) b-frozenH g b)

theorem frozenSlope_meas(g h:ℝ)(b:B):Measurable (frozenSlope g h b):=by
  unfold frozenSlope frozenSource fixedApply
  have Pot (a:ℝ):Measurable (fun t:ℝ=>Kfull a t 0):=(potential_cont (fullKernel a)).measurable
  exact measurable_const.mul
    (((Pot (g+h)).sub (measurable_const.mul (Happly_cont _ _).measurable)).sub
      ((Pot g).sub (measurable_const.mul (Happly_cont _ _).measurable)))

theorem frozenSlope_rep(g h:ℝ)(b:B):frozenSlopeH g h b=ᵐ[thermalMeasure] frozenSlope g h b:=by
  unfold frozenSlopeH frozenSlope
  filter_upwards [Lp.coeFn_smul h⁻¹ (frozenH (g+h) b-frozenH g b),
    Lp.coeFn_sub (frozenH (g+h) b) (frozenH g b),frozenH_rep (g+h) b,frozenH_rep g b] with t A B C D
  rw [A]
  change h⁻¹*(frozenH (g+h) b-frozenH g b) t=_
  rw [B]
  change h⁻¹*(frozenH (g+h) b t-frozenH g b t)=_
  rw [C,D]

theorem frozenSlope_bound{g h:ℝ}(H0:h≠0)(H:|h|≤1)(b:B)(t:ℝ):
    |frozenSlope g h b t|≤frozenCap g b*(1+|t|):=by
  let S:=Icc (g-1) (g+1)
  have Q(a:ℝ)(A:a∈S):|a|≤|g|+1:=by
    have D:|a-g|≤1:=abs_le.mpr ⟨by linarith [A.1],by linarith [A.2]⟩
    have U:=abs_add_le (a-g) g
    rw [sub_add_cancel] at U
    linarith
  have A:g∈S:=⟨by change g-1≤g;linarith,by change g≤g+1;linarith⟩
  have B:g+h∈S:=by
    have U:=abs_le.mp H
    exact ⟨by change g-1≤g+h;linarith [U.1],by change g+h≤g+1;linarith [U.2]⟩
  have J:=Convex.norm_image_sub_le_of_norm_deriv_le (f:=fun a=>frozenSource a b t)
    (fun a _=>(actual_frozen_source_jet a b t).differentiableAt)
    (fun a A=>by rw [(actual_frozen_source_jet a b t).deriv,Real.norm_eq_abs];exact frozenJet_bound (Q a A) b t)
    (convex_Icc (g-1) (g+1)) A B
  rw [Real.norm_eq_abs,Real.norm_eq_abs,add_sub_cancel_left] at J
  unfold frozenSlope
  rw [abs_mul,abs_inv]
  exact (mul_le_mul_of_nonneg_left J (by positivity)).trans_eq (by
    have T:|h|≠0:=abs_ne_zero.mpr H0
    field_simp [T] <;>ring)

theorem frozenSlope_pointwise(g:ℝ)(b:B)(t:ℝ):
    Tendsto (fun h=>frozenSlope g h b t) (𝓝[≠] 0) (𝓝 (frozenJet g b t)):=
 (actual_frozen_source_jet g b t).tendsto_slope_zero

theorem actual_frozen_H_jet(g:ℝ)(b:B):HasDerivAt (fun a=> frozenH a b) (frozenJetH g b) g:=by
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  change Tendsto (fun h=>frozenSlopeH g h b) (𝓝[≠] 0) (𝓝 (frozenJetH g b))
  have Hpos:∀ᶠ h:ℝ in 𝓝[≠] 0,h≠0∧|h|≤1:=by
    have C:∀ᶠ h:ℝ in 𝓝 0,|h|<1:=(continuous_abs.tendsto 0).eventually_lt_const (by norm_num)
    filter_upwards [self_mem_nhdsWithin,C.filter_mono nhdsWithin_le_nhds] with h A B
    exact ⟨A,B.le⟩
  let C:=frozenCap g b
  have C0:0≤C:=frozenCap_nonneg g b
  have D:Tendsto (fun h=>∫t,(frozenSlope g h b t-frozenJet g b t)^2 ∂thermalMeasure)
      (𝓝[≠] 0) (𝓝 0):=by
    have T:=tendsto_integral_filter_of_dominated_convergence (μ:=thermalMeasure)
      (F:=fun h t=>(frozenSlope g h b t-frozenJet g b t)^2)
      (f:=fun _:ℝ=>(0:ℝ)) (bound:=fun t=>(2*C)^2*(1+|t|)^2)
      (Eventually.of_forall (fun h=>(((frozenSlope_meas g h b).sub (frozenJet_meas g b)).pow_const 2).aestronglyMeasurable))
      (show ∀ᶠ h:ℝ in 𝓝[≠] 0,∀ᵐ t ∂thermalMeasure,‖(frozenSlope g h b t-frozenJet g b t)^2‖≤(2*C)^2*(1+|t|)^2 from by
        filter_upwards [Hpos] with h H
        apply ae_of_all
        intro t
        rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),←sq_abs]
        have Z:|frozenSlope g h b t-frozenJet g b t|≤2*C*(1+|t|):=by
          apply (abs_sub _ _).trans
          linarith [frozenSlope_bound (g:=g) H.1 H.2 b t,
            frozenJet_bound (show |g|≤|g|+1 by linarith) b t]
        exact (pow_le_pow_left₀ (abs_nonneg _) Z 2).trans_eq (by ring))
      (thermal_abs_square_L1.const_mul ((2*C)^2))
      (ae_of_all _ (fun t=>by
        simpa only [sub_self,zero_pow (by decide:2≠(0:ℕ))] using
          ((frozenSlope_pointwise g b t).sub_const (frozenJet g b t)).pow 2))
    simpa only [integral_zero] using T
  have Q:frozenJetH g b=ᵐ[thermalMeasure] frozenJet g b:=(frozenJet_memLp g b).coeFn_toLp
  have U:Tendsto (fun h=>‖frozenSlopeH g h b-frozenJetH g b‖^2) (𝓝[≠] 0) (𝓝 0):=
    D.congr (fun h=>(H_representative_square _ _ _ _ (frozenSlope_rep g h b) Q).symm)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have T:=(Real.continuous_sqrt.continuousAt (x:=0)).tendsto.comp U
  simpa only [Function.comp_def,Real.sqrt_sq_eq_abs,abs_of_nonneg (norm_nonneg _),Real.sqrt_zero] using T

#print axioms actual_frozen_H_jet
end AdS5CFT4.Perturbative.BES.Cusp
