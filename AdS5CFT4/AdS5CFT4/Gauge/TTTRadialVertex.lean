import AdS5CFT4.Gauge.TTTMetricJet
/-! The TT graviton radial kinetic cubic from the original raised
extrinsic curvature. At the background the four-dimensional trace
of h and its radial derivative vanish, while the matrices themselves
need not commute. The actual quadratic coefficient is
−Tr(h_z²)/4 and the actual cubic coefficient is Tr(h h_z²)/2,
with common L³/z³ and EH prefactor kept separate. -/
noncomputable section
namespace AdS5CFT4.Gauge.GravitonCubic
open Matrix Real Filter
open scoped BigOperators Topology

theorem product_jet {A B:ℝ→M}{A' B':M}
    (a:∀i j,HasDerivAt (fun t=>A t i j) (A' i j) 0)
    (b:∀i j,HasDerivAt (fun t=>B t i j) (B' i j) 0)(i j:I):
    HasDerivAt (fun t=>(A t*B t) i j) ((A'*B 0+A 0*B') i j) 0:=by
  have J:∀k:I,HasDerivAt (fun t=>A t i k*B t k j)
      (A' i k*B 0 k j+A 0 i k*B' k j) 0:=fun k=>(a i k).fun_mul (b k j)
  have H:=HasDerivAt.fun_sum (u:=Finset.univ) (fun k _=>J k)
  simpa only [Matrix.mul_apply,Matrix.add_apply,Finset.sum_add_distrib] using H

theorem trace_jet {A:ℝ→M}{B:M}(h:∀i j,HasDerivAt (fun t=>A t i j) (B i j) 0):
    HasDerivAt (fun t=>(A t).trace) B.trace 0:=by
  unfold Matrix.trace Matrix.diag
  exact HasDerivAt.fun_sum (u:=Finset.univ) (fun i _=>h i i)

def raisedSlope (H D:M)(t:ℝ):M:=inv H t*D
@[simp] theorem raised_zero(H D:M):raisedSlope H D 0=D:=by simp [raisedSlope]

theorem raised_jet(H D:M)(i j:I):
    HasDerivAt (fun t=>raisedSlope H D t i j) (-(H*D) i j) 0:=by
  have J:=product_jet (A:=inv H) (A':=-H) (B:=fun _=>D) (B':=0)
    (fun i j=>actual_inverse_jet H i j) (fun i j=>hasDerivAt_const 0 (D i j)) i j
  simpa only [raisedSlope,Matrix.neg_apply,Matrix.zero_apply,Matrix.mul_zero,add_zero,neg_mul] using J

theorem raised_trace_jet(H D:M):
    HasDerivAt (fun t=>(raisedSlope H D t).trace) (-(H*D).trace) 0:=by
  have J:=trace_jet (A:=raisedSlope H D) (B:=-(H*D)) (raised_jet H D)
  simpa only [Matrix.trace_neg] using J

theorem raised_square_jet(H D:M):
    HasDerivAt (fun t=>(raisedSlope H D t*raisedSlope H D t).trace)
      (-2*((H*D)*D).trace) 0:=by
  let A:=raisedSlope H D
  have J:=trace_jet (A:=fun t=>A t*A t) (B:=-(H*D)*A 0+A 0*(-(H*D)))
    (fun i j=>product_jet (raised_jet H D) (raised_jet H D) i j)
  change HasDerivAt (fun t=>(raisedSlope H D t*raisedSlope H D t).trace)
    ((-(H*D)*raisedSlope H D 0+raisedSlope H D 0*(-(H*D))).trace) 0 at J
  rw [raised_zero,neg_mul,mul_neg,Matrix.trace_add,Matrix.trace_neg,Matrix.trace_neg,
    Matrix.trace_mul_comm D (H*D)] at J
  exact J.congr_deriv (by ring)

def radialFactor (H D:M)(t:ℝ):ℝ:=
  vol H t*((raisedSlope H D t).trace^2-(raisedSlope H D t*raisedSlope H D t).trace)/4

theorem radial_quadratic (H D:M)(d0:D.trace=0):
    radialFactor H D 0=-(D*D).trace/4:=by simp [radialFactor,d0]

theorem actual_radial_cubic(H D:M)(h0:H.trace=0)(d0:D.trace=0):
    HasDerivAt (radialFactor H D) (((H*D)*D).trace/2) 0:=by
  have A:=volume_jet H
  have B:HasDerivAt (fun t=>(raisedSlope H D t).trace^2) 0 0:=by
    simpa only [raised_zero,d0,pow_two,mul_zero,zero_mul,zero_add] using (raised_trace_jet H D).fun_mul (raised_trace_jet H D)
  have C:=raised_square_jet H D
  have E:=((A.fun_mul (B.fun_sub C)).div_const 4)
  rw [h0,zero_div,vol_zero,raised_zero,d0] at E
  change HasDerivAt (radialFactor H D) _ 0 at E
  exact E.congr_deriv (by ring)

def radialAction (L z:ℝ)(H D:M)(t:ℝ):ℝ:=L^3/z^3*t^2*radialFactor H D t

theorem physical_radial_coefficient {L z:ℝ}(L0:0<L)(z0:0<z)(H D:M)
    (h0:H.trace=0)(d0:D.trace=0):
    Tendsto (fun t:ℝ=>(radialAction L z H D t+L^3/z^3*t^2*(D*D).trace/4)/t^3)
      (𝓝[≠] 0) (𝓝 (L^3/z^3*((H*D)*D).trace/2)):=by
  have J:=(actual_radial_cubic H D h0 d0).tendsto_slope_zero
  have T: Tendsto (fun t:ℝ=>L^3/z^3*(t⁻¹*(radialFactor H D (0+t)-radialFactor H D 0)))
      (𝓝[≠] 0) (𝓝 (L^3/z^3*(((H*D)*D).trace/2))):=tendsto_const_nhds.mul J
  rw [show L^3/z^3*(((H*D)*D).trace/2)=L^3/z^3*((H*D)*D).trace/2 by ring] at T
  apply T.congr'
  filter_upwards [self_mem_nhdsWithin (s:={(0:ℝ)}ᶜ)] with t ht
  have n:t≠0:=ht
  rw [zero_add,radial_quadratic H D d0]
  unfold radialAction
  field_simp [n,z0.ne'] <;>ring

#print axioms actual_radial_cubic
#print axioms physical_radial_coefficient
end AdS5CFT4.Gauge.GravitonCubic
