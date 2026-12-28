import AdS5CFT4.Perturbative.BESPlateauTrialProfile
/-! Genuine Bessel-band plateau via the original angular definition and
absolute product-integral interchange. Its uniformly controlled tail
will be used for the actual Hilbert trial residual. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BES.Cusp
open Real MeasureTheory Set
open scoped Interval
set_option backward.isDefEq.respectTransparency false
abbrev θVolume:Measure ℝ:=volume.restrict (Ioc (0:ℝ) π)
def plateauPair(r:ℝ)(p:ℝ×ℝ):ℝ:=plateau p.1*cos (2*r*p.1*cos p.2)
theorem plateauPair_L1(r:ℝ):Integrable (plateauPair r) (positiveVolume.prod θVolume):=by
  have C:Measurable (plateauPair r):=by
    unfold plateauPair
    exact (plateau_meas.comp measurable_fst).mul ((show Continuous (fun p:ℝ×ℝ=>cos (2*r*p.1*cos p.2)) by fun_prop).measurable)
  apply (plateau_L1.norm.comp_fst θVolume).mono' C.aestronglyMeasurable
  exact ae_of_all _ fun p=>by
    change ‖plateau p.1*cos (2*r*p.1*cos p.2)‖≤‖plateau p.1‖
    rw [Real.norm_eq_abs,abs_mul,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (abs_cos_le_one _) (abs_nonneg _)).trans_eq (mul_one _)
theorem plateau_bessel_band {r:ℝ}(R:|r|≤1):
    (∫x,plateau x*bessel0 (r*x) ∂positiveVolume)=1:=by
  have E:(∫x,plateau x*bessel0 (r*x) ∂positiveVolume)=
      (1/π)*∫x,∫θ,plateauPair r (x,θ) ∂θVolume ∂positiveVolume:=by
    rw [←integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun x=>by
      change plateau x*bessel0 (r*x)=_
      unfold bessel0 θVolume plateauPair
      rw [intervalIntegral.integral_of_le pi_pos.le]
      change plateau x*(1/π*(∫θ in Ioc (0:ℝ) π,cos (2*(r*x)*cos θ)))=
        1/π*(∫θ in Ioc (0:ℝ) π,plateau x*cos (2*r*x*cos θ))
      rw [integral_const_mul]
      have X:(fun θ:ℝ=>cos (2*(r*x)*cos θ))=fun θ=>cos (2*r*x*cos θ):=by funext θ;congr 1;ring
      rw [X];ring
  rw [E,integral_integral_swap (f:=fun x θ=>plateauPair r (x,θ)) (plateauPair_L1 r)]
  have F:(∫θ,∫x,plateauPair r (x,θ) ∂positiveVolume ∂θVolume)=∫θ,(1:ℝ) ∂θVolume:=by
    apply integral_congr_ae
    exact ae_of_all _ fun θ=>by
      have C:|2*r*cos θ|≤2:=by
        rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num:(0:ℝ)≤2)]
        have B:=mul_le_mul R (abs_cos_le_one θ) (abs_nonneg _) zero_le_one
        linarith
      have X:(fun x:ℝ=>plateauPair r (x,θ))=fun x=>plateau x*cos ((2*r*cos θ)*x):=by
        funext x
        change plateau x*cos (2*r*x*cos θ)=plateau x*cos ((2*r*cos θ)*x)
        rw [show 2*r*x*cos θ=(2*r*cos θ)*x by ring]
      change (∫x,plateauPair r (x,θ) ∂positiveVolume)=1
      rw [X,plateau_cos_band C]
  rw [F]
  change (1/π)*(∫θ in Ioc (0:ℝ) π,(1:ℝ))=_
  rw [←intervalIntegral.integral_of_le pi_pos.le]
  simp [pi_ne_zero]
theorem plateau_bessel_L1(r:ℝ):Integrable (fun x=>plateau x*bessel0 (r*x)) positiveVolume:=by
  apply plateau_L1.norm.mono'
    (plateau_meas.mul (continuous_bessel0.comp (continuous_const.mul continuous_id)).measurable).aestronglyMeasurable
  exact ae_of_all _ fun x=>by
    change ‖plateau x*bessel0 (r*x)‖≤‖plateau x‖
    rw [Real.norm_eq_abs,abs_mul,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (bessel0_bound _) (abs_nonneg _)).trans_eq (mul_one _)
theorem plateau_bessel_tail {g:ℝ}(G:0 < g)(r:ℝ):
    |∫x in Ioi g,plateau x*bessel0 (r*x)|≤2/(π*g):=by
  have I:IntegrableOn (fun x:ℝ=>(2/π)*x^(-2:ℝ)) (Ioi g):=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) G).const_mul _
  have E:∀ᵐ x ∂volume.restrict (Ioi g),‖plateau x*bessel0 (r*x)‖≤(2/π)*x^(-2:ℝ):=by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x X
    have X0:0 < x:=G.trans X
    rw [Real.norm_eq_abs,abs_mul,Real.rpow_neg X0.le,Real.rpow_two]
    have A:|plateau x| * |bessel0 (r*x)|≤2/(π*x^2):=
      ((mul_le_mul_of_nonneg_left (bessel0_bound _) (abs_nonneg _)).trans_eq (mul_one _)).trans (plateau_tail_bound X0)
    convert A using 1;ring
  have N:=norm_integral_le_of_norm_le I E
  rw [Real.norm_eq_abs,integral_const_mul,integral_Ioi_rpow_of_lt (by norm_num) G] at N
  have F:(2/π)*(-g^((-2:ℝ)+1)/((-2:ℝ)+1))=2/(π*g):=by
    rw [show (-2:ℝ)+1= -1 by norm_num,Real.rpow_neg_one];ring
  rwa [F] at N

theorem plateau_truncated_residual {g r:ℝ}(G:0 < g)(R:|r|≤1):
    |1-(∫x in (0:ℝ)..g,plateau x*bessel0 (r*x))|≤2/(π*g):=by
  rw [←plateau_bessel_band R,
    ←intervalIntegral.integral_Ioi_sub_Ioi (plateau_bessel_L1 r) G.le]
  change |(∫x in Ioi (0:ℝ),plateau x*bessel0 (r*x))-(
    (∫x in Ioi (0:ℝ),plateau x*bessel0 (r*x))-(∫x in Ioi g,plateau x*bessel0 (r*x)))|≤_
  rw [sub_sub_cancel]
  exact plateau_bessel_tail G r
end AdS5CFT4.Perturbative.BES.Cusp
#print axioms AdS5CFT4.Perturbative.BES.Cusp.plateau_truncated_residual
