import AdS5CFT4.Perturbative.BESDHMCauchyConstant

/-! Actual uniform pole subtraction on the radial first circle.
The physical angular logarithm has the just-proved chord bound;
no principal-value interchange or assumed boundary smoothness. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BES
open Real Complex MeasureTheory Set Filter
open scoped Topology

def radialPoint(r ψ:ℝ):ℂ:=(r:ℂ)*circular 1 ψ

theorem radial_norm(r ψ:ℝ):‖radialPoint r ψ‖=|r|:=by
  rw [radialPoint,norm_mul,Complex.norm_real,circular_norm,mul_one,Real.norm_eq_abs]

theorem unit_radial_sq(z w:ℂ)(Z:‖z‖=1)(W:‖w‖=1)(r:ℝ):
    ‖(r:ℂ)*w-z‖^2=(r-1)^2+r*‖w-z‖^2:=by
  have U:Complex.normSq z=1:=by rw [Complex.normSq_eq_norm_sq,Z,one_pow]
  have V:Complex.normSq w=1:=by rw [Complex.normSq_eq_norm_sq,W,one_pow]
  simp only [Complex.normSq_apply] at U V
  rw [Complex.sq_norm,Complex.sq_norm]
  simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_mul,sub_zero,zero_add]
  calc
    _ = r^2*(w.re*w.re+w.im*w.im)+(z.re*z.re+z.im*z.im)-2*r*(w.re*z.re+w.im*z.im):=by ring
    _ = _:=by
      linear_combination (r^2-r)*V+(1-r)*U

theorem radial_chord_bound(r θ ψ:ℝ)(R:1/2≤r):
    ‖circular 1 θ-circular 1 ψ‖≤2*‖radialPoint r ψ-circular 1 θ‖:=by
  have H:=unit_radial_sq (circular 1 θ) (circular 1 ψ) (circular_norm _ _) (circular_norm _ _) r
  rw [norm_sub_rev (circular 1 ψ)] at H
  change ‖radialPoint r ψ-circular 1 θ‖^2=_ at H
  have G:1/2*‖circular 1 θ-circular 1 ψ‖^2≤r*‖circular 1 θ-circular 1 ψ‖^2:=
    mul_le_mul_of_nonneg_right R (sq_nonneg _)
  have P:‖circular 1 θ-circular 1 ψ‖^2≤(2*‖radialPoint r ψ-circular 1 θ‖)^2:=by
    nlinarith [sq_nonneg (r-1),sq_nonneg ‖radialPoint r ψ-circular 1 θ‖]
  simpa only [abs_of_nonneg (norm_nonneg _),abs_of_nonneg (show 0≤2*‖radialPoint r ψ-circular 1 θ‖ by positivity)] using sq_le_sq.mp P

theorem exteriorKernel_norm_bound(y:ℂ)(Y:1<‖y‖)(φ:ℝ):
    ‖exteriorKernel y φ‖≤1/(‖y‖-1):=by
  rw [exteriorKernel,norm_div,circular_norm]
  have B:‖y‖-1≤‖y-circular 1 φ‖:=by
    simpa only [circular_norm] using norm_sub_norm_le y (circular 1 φ)
  exact one_div_le_one_div_of_le (sub_pos.mpr Y) B

def radialDiff(g ℓ:ℝ)(y:ℂ)(ψ r:ℝ)(p:ℝ×ℝ):ℂ:=
    exteriorKernel (radialPoint r ψ) p.1*exteriorKernel y p.2*
      ((gammaKernel g ℓ p:ℂ)-(gammaKernel g ℓ (ψ,p.2):ℂ))

theorem radialDiff_bound(g ℓ:ℝ)(y:ℂ)(Y:1<‖y‖)(ψ r:ℝ)(R:1/2≤r)(p:ℝ×ℝ):
    ‖radialDiff g ℓ y ψ r p‖≤(2*chordLip g ℓ)/(‖y‖-1):=by
  have A:=actual_gamma_chord g ℓ p.1 ψ p.2
  have B:=radial_chord_bound r p.1 ψ R
  have C:‖(gammaKernel g ℓ p:ℂ)-(gammaKernel g ℓ (ψ,p.2):ℂ)‖≤
      (2*chordLip g ℓ)*‖radialPoint r ψ-circular 1 p.1‖:=by
    apply A.trans
    calc _≤chordLip g ℓ*(2*‖radialPoint r ψ-circular 1 p.1‖):=
      mul_le_mul_of_nonneg_left B (chordLip_nonneg g ℓ)
         _=_:=by ring
  have D:‖exteriorKernel (radialPoint r ψ) p.1‖*
      ‖(gammaKernel g ℓ p:ℂ)-(gammaKernel g ℓ (ψ,p.2):ℂ)‖≤2*chordLip g ℓ:=by
    rw [exteriorKernel,norm_div,circular_norm]
    by_cases Z:‖radialPoint r ψ-circular 1 p.1‖=0
    · rw [Z,div_zero,zero_mul];positivity [chordLip_nonneg g ℓ]
    · rw [one_div,←div_eq_inv_mul]
      exact (div_le_iff₀ (lt_of_le_of_ne (norm_nonneg _) (fun h=>Z h.symm))).mpr C
  rw [radialDiff,norm_mul,norm_mul, mul_comm ‖exteriorKernel (radialPoint r ψ) p.1‖,
    mul_assoc,div_eq_mul_inv]
  exact mul_le_mul (exteriorKernel_norm_bound y Y p.2) D
    (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity [chordLip_nonneg g ℓ])
    |>.trans_eq (by ring)

theorem radialDiff_measurable(g ℓ:ℝ)(y:ℂ)(ψ r:ℝ):Measurable (radialDiff g ℓ y ψ r):=by
  unfold radialDiff exteriorKernel
  have C:Continuous (fun p:ℝ×ℝ=>(gammaKernel g ℓ p:ℂ)):=Complex.continuous_ofReal.comp (gammaKernel_cont g ℓ)
  have F:Continuous (fun p:ℝ×ℝ=>(gammaKernel g ℓ (ψ,p.2):ℂ)):=C.comp (continuous_const.prodMk continuous_snd)
  have A:Continuous (fun p:ℝ×ℝ=>circular 1 p.1):=(circular_cont 1).comp continuous_fst
  have B:Continuous (fun p:ℝ×ℝ=>circular 1 p.2):=(circular_cont 1).comp continuous_snd
  exact ((A.measurable.div (measurable_const.sub A.measurable)).mul
    (B.measurable.div (measurable_const.sub B.measurable))).mul (C.measurable.sub F.measurable)

private theorem radial_rational_cont(z w a b:ℂ)(N:w≠z):
    ContinuousAt (fun r:ℝ=>z/((r:ℂ)*w-z)*a*b) (1:ℝ):=by
  have A:Continuous (fun r:ℝ=>(r:ℂ)*w-z):=
    (Complex.continuous_ofReal.mul continuous_const).sub continuous_const
  have N1:(1:ℂ)*w-z≠0:=by rw [one_mul];exact sub_ne_zero.mpr N
  have C:ContinuousAt (fun _:ℝ=>z) (1:ℝ):=continuousAt_const
  have V:=C.div (A.continuousAt (x:=1)) N1
  have X:ContinuousAt (fun _:ℝ=>a) (1:ℝ):=continuousAt_const
  have Y:ContinuousAt (fun _:ℝ=>b) (1:ℝ):=continuousAt_const
  exact (V.mul X).mul Y

theorem radialDiff_contAt(g ℓ:ℝ)(y:ℂ)(ψ:ℝ)(p:ℝ×ℝ):
    ContinuousAt (fun r:ℝ=>radialDiff g ℓ y ψ r p) 1:=by
  by_cases H:circular 1 p.1=circular 1 ψ
  · have E:‖(gammaKernel g ℓ p:ℂ)-(gammaKernel g ℓ (ψ,p.2):ℂ)‖=0:=by
      have A:=actual_gamma_chord g ℓ p.1 ψ p.2
      rw [H,sub_self,norm_zero,mul_zero] at A
      exact le_antisymm A (norm_nonneg _)
    have F:=norm_eq_zero.mp E
    simp only [radialDiff,F,mul_zero]
    exact continuousAt_const
  · exact radial_rational_cont _ _ _ _ (fun h=>H h.symm)

theorem actual_radialDiff_cont(g ℓ:ℝ)(y:ℂ)(Y:1<‖y‖)(ψ:ℝ):
    Tendsto (fun r:ℝ=>∫p,radialDiff g ℓ y ψ r p ∂fullPair) (𝓝 1)
      (𝓝 (∫p,radialDiff g ℓ y ψ 1 p ∂fullPair)):=by
  apply tendsto_integral_filter_of_dominated_convergence
    (bound:=fun _:ℝ×ℝ=>(2*chordLip g ℓ)/(‖y‖-1))
  · exact Eventually.of_forall (fun r=>(radialDiff_measurable g ℓ y ψ r).aestronglyMeasurable)
  · filter_upwards [Ioi_mem_nhds (show (1/2:ℝ)<1 by norm_num)] with r R
    exact ae_of_all _ (radialDiff_bound g ℓ y Y ψ r R.le)
  · exact integrable_const _
  · exact ae_of_all _ (fun p=>radialDiff_contAt g ℓ y ψ p)

#print axioms radial_chord_bound
#print axioms actual_radialDiff_cont
end AdS5CFT4.Perturbative.BES
