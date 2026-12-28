import AdS5CFT4.Perturbative.BESDHMSubtractedRadial

/-! Actual first-circle radial jump for arbitrary real physical g
and fixed second spectral parameter strictly exterior. The exterior
DHM function is the literal original angular double integral on both
radial sides (not an already analytically continued crossed branch).
The difference is the single remaining circle of the original
continuous log-Gamma kernel, in the source orientation of this lane. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BES
open Real Complex MeasureTheory Set Filter
open scoped Topology Interval

def firstJump(g ℓ:ℝ)(y:ℂ)(ψ:ℝ):ℂ:=
    circleFactor*∫φ,exteriorKernel y φ*(gammaKernel g ℓ (ψ,φ):ℂ) ∂fullAngle

def subtractedDHM(g ℓ:ℝ)(y:ℂ)(ψ r:ℝ):ℂ:=
    circleFactor^2*∫p,radialDiff g ℓ y ψ r p ∂fullPair

theorem radialDiff_L1(g ℓ:ℝ)(y:ℂ)(Y:1<‖y‖)(ψ r:ℝ)(R:1/2≤r):
    Integrable (radialDiff g ℓ y ψ r) fullPair:=
  (integrable_const (2*chordLip g ℓ/(‖y‖-1))).mono'
    (radialDiff_measurable g ℓ y ψ r).aestronglyMeasurable
    (ae_of_all _ (radialDiff_bound g ℓ y Y ψ r R))

theorem actual_radial_split(g ℓ:ℝ)(y:ℂ)(Y:1<‖y‖)(ψ r:ℝ)(R:1/2≤r)(N:r≠1):
    exteriorDHM g ℓ (radialPoint r ψ) y=
      subtractedDHM g ℓ y ψ r+
        circleFactor^2*(∫θ,exteriorKernel (radialPoint r ψ) θ ∂fullAngle)*
        (∫φ,exteriorKernel y φ*(gammaKernel g ℓ (ψ,φ):ℂ) ∂fullAngle):=by
  let F:=exteriorKernel (radialPoint r ψ)
  let G:=fun φ=>exteriorKernel y φ*(gammaKernel g ℓ (ψ,φ):ℂ)
  have A:Integrable F fullAngle:=(exteriorKernel_cont_of_ne _ (by
    rw [radial_norm,abs_of_nonneg (by linarith)]
    exact N)).integrableOn_Ioc
  have B:Integrable G fullAngle:=((exteriorKernel_cont_of_ne y Y.ne').mul
    (Complex.continuous_ofReal.comp ((gammaKernel_cont g ℓ).comp
      (continuous_const.prodMk continuous_id)))).integrableOn_Ioc
  have E:(fun p:ℝ×ℝ=>exteriorKernel (radialPoint r ψ) p.1*
      exteriorKernel y p.2*(gammaKernel g ℓ p:ℂ))=
      fun p=>radialDiff g ℓ y ψ r p+F p.1*G p.2:=by
    funext p
    unfold radialDiff F G
    ring
  rw [exteriorDHM,E,integral_add (radialDiff_L1 g ℓ y Y ψ r R) (A.mul_prod B)]
  rw [fullPair,integral_prod_mul]
  unfold F G subtractedDHM fullPair
  ring

theorem actual_exterior_radial(g ℓ:ℝ)(y:ℂ)(Y:1<‖y‖)(ψ r:ℝ)(R:1<r):
    exteriorDHM g ℓ (radialPoint r ψ) y=subtractedDHM g ℓ y ψ r:=by
  rw [actual_radial_split g ℓ y Y ψ r (by linarith) R.ne',
    actual_kernel_constant_exterior _ (by rw [radial_norm,abs_of_pos (by linarith)];exact R),
    mul_zero,zero_mul,add_zero]

theorem actual_interior_radial(g ℓ:ℝ)(y:ℂ)(Y:1<‖y‖)(ψ r:ℝ)(R:1/2≤r)(T:r<1):
    exteriorDHM g ℓ (radialPoint r ψ) y=subtractedDHM g ℓ y ψ r-firstJump g ℓ y ψ:=by
  rw [actual_radial_split g ℓ y Y ψ r R T.ne,
    actual_kernel_constant_interior _ (by rw [radial_norm];positivity [show 0<r by linarith])
      (by rw [radial_norm,abs_of_nonneg (by linarith)];exact T)]
  unfold firstJump circleFactor
  field_simp [show (π:ℂ)≠0 by exact_mod_cast pi_ne_zero]
  <;>ring

theorem actual_first_circle_exterior_limit(g ℓ:ℝ)(y:ℂ)(Y:1<‖y‖)(ψ:ℝ):
    Tendsto (fun r:ℝ=>exteriorDHM g ℓ (radialPoint r ψ) y) (𝓝[>] 1)
      (𝓝 (subtractedDHM g ℓ y ψ 1)):=by
  have H: Tendsto (subtractedDHM g ℓ y ψ) (𝓝 1) (𝓝 (subtractedDHM g ℓ y ψ 1)):=
    tendsto_const_nhds.mul (actual_radialDiff_cont g ℓ y Y ψ)
  apply (H.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (1:ℝ))] with r R
  exact (actual_exterior_radial g ℓ y Y ψ r R).symm

theorem actual_first_circle_interior_limit(g ℓ:ℝ)(y:ℂ)(Y:1<‖y‖)(ψ:ℝ):
    Tendsto (fun r:ℝ=>exteriorDHM g ℓ (radialPoint r ψ) y) (𝓝[<] 1)
      (𝓝 (subtractedDHM g ℓ y ψ 1-firstJump g ℓ y ψ)):=by
  have H: Tendsto (subtractedDHM g ℓ y ψ) (𝓝 1) (𝓝 (subtractedDHM g ℓ y ψ 1)):=
    tendsto_const_nhds.mul (actual_radialDiff_cont g ℓ y Y ψ)
  apply ((H.sub tendsto_const_nhds).mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin (s:=Iio (1:ℝ)),
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (show (1/2:ℝ)<1 by norm_num))] with r R T
  exact (actual_interior_radial g ℓ y Y ψ r T.le R).symm

#print axioms actual_first_circle_exterior_limit
#print axioms actual_first_circle_interior_limit
end AdS5CFT4.Perturbative.BES
