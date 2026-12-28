import AdS5CFT4.Protected.KKSpinTwoTenChart
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
/-! Match the two actual differential descriptions of the spin-two
operator in the physical chart. The base logarithmic-volume terms
are evaluated before separating the radial and angular modes. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.Shear
open Real Filter Angular
open scoped Topology
lemma radial_second_at(k:ℝ){θ:ℝ}(hs:0<sin θ):
 DifferentiableAt ℝ (deriv (radialMode k)) θ:=by
 have e:deriv (radialMode k)=ᶠ[𝓝 θ] (fun t=>k*sin t^(k-1)*cos t):=by
  have q:∀ᶠ t in 𝓝 θ,0<sin t:=continuous_sin.continuousAt.eventually (lt_mem_nhds hs)
  filter_upwards [q] with t ht using (psin k ht).deriv
 have h:DifferentiableAt ℝ (fun t=>k*sin t^(k-1)*cos t) θ:=by fun_prop (disch:=exact hs.ne')
 exact (h.hasDerivAt.congr_of_eventuallyEq e).differentiableAt
lemma actual_angular_trace(k θ φ:ℝ)(hs:0<sin θ)(hc:0<cos θ):
 actualSphereLap 3 k θ φ=
 (deriv (deriv (radialMode k)) θ+(cos θ/sin θ-3*sin θ/cos θ)*deriv (radialMode k) θ)*phaseMode k φ+
 radialMode k θ/(sin θ)^2*deriv (deriv (phaseMode k)) φ:=by
 have w:HasDerivAt (volumeWeight 3)
   (cos θ*cos θ^3-3*sin θ^2*cos θ^2) θ:=by
  unfold volumeWeight
  rw [show (3:ℝ)=(3:ℕ) by norm_num];simp only [rpow_natCast]
  convert (hasDerivAt_sin θ).mul ((hasDerivAt_cos θ).pow 3) using 1 <;>
    simp only [Pi.pow_apply] <;> ring
 have D:=w.mul (radial_second_at k hs).hasDerivAt
 rw [actualSphereLap]
 change HasDerivAt (fun t=>volumeWeight 3 t*deriv (radialMode k) t) _ θ at D
 rw [D.deriv];unfold volumeWeight
 have h3:cos θ^(3:ℝ)=cos θ^(3:ℕ):=by rw [←rpow_natCast];norm_num
 rw [h3]
 field_simp [hs.ne',hc.ne'];ring
def chartWaveBox(d k z θ φ:ℝ):ℝ:=physicalShearBox z θ
 (deriv (fun t=>wave d k t θ φ) z)
 (deriv (deriv (fun t=>wave d k t θ φ)) z)
 (deriv (fun t=>wave d k z t φ) θ)
 (deriv (deriv (fun t=>wave d k z t φ)) θ)
 (deriv (deriv (fun t=>wave d k z θ t)) φ)
lemma scale_derivs(c:ℝ)(F:ℝ→ℝ):
 deriv (fun t=>c*F t)=(fun t=>c*deriv F t) ∧
 deriv (deriv (fun t=>c*F t))=(fun t=>c*deriv (deriv F) t):=by
 have e(f:ℝ→ℝ):deriv (fun t=>c*f t)=fun t=>c*deriv f t:=by
  funext t;simpa [iteratedDeriv_one] using (iteratedDeriv_const_mul_field (n:=1) (x:=t) c f)
 exact ⟨e F,by rw [e F,e (deriv F)]⟩
theorem actual_chart_wave(d k z θ φ:ℝ)(hz:0<z)(hs:0<sin θ)(hc:0<cos θ):
 chartWaveBox d k z θ φ=physicalOperator d k z θ φ:=by
 unfold chartWaveBox
 rw [chart_reduce hz.ne']
 unfold wave
 have A:(fun t:ℝ=>t^d*radialMode k θ*phaseMode k φ)=fun t=>(radialMode k θ*phaseMode k φ)*t^d:=by funext;ring
 have B:(fun t:ℝ=>z^d*radialMode k t*phaseMode k φ)=fun t=>(z^d*phaseMode k φ)*radialMode k t:=by funext;ring
 rw [A,B,(scale_derivs (radialMode k θ*phaseMode k φ) (fun t:ℝ=>t^d)).2,
   (scale_derivs (radialMode k θ*phaseMode k φ) (fun t:ℝ=>t^d)).1,
   (scale_derivs (z^d*phaseMode k φ) (radialMode k)).2,
   (scale_derivs (z^d*phaseMode k φ) (radialMode k)).1,
   (scale_derivs (z^d*radialMode k θ) (phaseMode k)).2]
 rw [physicalOperator,actual_angular_trace k θ φ hs hc]
 unfold radialBulk;ring
end AdS5CFT4.Protected.KK.Shear
#print axioms AdS5CFT4.Protected.KK.Shear.actual_chart_wave
