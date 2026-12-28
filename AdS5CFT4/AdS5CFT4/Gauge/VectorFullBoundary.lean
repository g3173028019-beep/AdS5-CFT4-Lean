import AdS5CFT4.Gauge.VectorFullCanonical
/-! Source-free gravitational helicity-one mode: normalizable
radial charge finite, both actual metric potentials tend to zero.
Regular EF horizon charge and derivative imply the physical
static ingoing endpoint work. No additional Maxwell boundary
condition is imposed on the metric perturbations. -/
noncomputable section
namespace AdS5CFT4.Gauge.VectorFull
open Real Complex Set Filter
open AdS5CFT4.Gauge.ShearSpectral
open AdS5CFT4.Gauge.ShearSpectral.RealFrequency (exterior UP)
open AdS5CFT4.Gauge.TensorMomentum (clock)
open AdS5CFT4.Gauge.MaxwellStatic
open AdS5CFT4.Gauge.ShearSpectral.ComplexDamped (workC)
open scoped Topology ComplexConjugate
def NoMetricSource(V X:ℝ→ℂ):Prop:=
    Tendsto (fun x=>V (1/x)) (𝓝[>] (0:ℝ)) (𝓝 0)∧
    Tendsto (fun x=>X (1/x)) (𝓝[>] (0:ℝ)) (𝓝 0)
theorem actual_UV_metric_source {q:ℂ}{k:ℝ}{V X:ℝ→ℂ}(F:NoMetricSource V X):
    Tendsto (E q k V X) (𝓝[>] (0:ℝ)) (𝓝 0):=by
  have A:=((F.2.const_mul q).add (F.1.const_mul (k:ℂ))).const_mul (k:ℂ)
  change Tendsto (fun x:ℝ=>(k:ℂ)*(q*X (1/x)+(k:ℂ)*V (1/x))) (𝓝[>] 0) (𝓝 0)
  simpa using A
theorem actual_UV_work {q:ℂ}{U S:ℝ→ℂ}{Ub:ℂ}
    (U0:Tendsto U (𝓝[>] (0:ℝ)) (𝓝 Ub))(S0:Tendsto S (𝓝[>] (0:ℝ)) (𝓝 0)):
    Tendsto (fun x=>workC (canonical q U S x)) (𝓝[>] (0:ℝ)) (𝓝 0):=by
  have A:=clock_uv (-q)
  have B:=A.mul U0
  have C: Tendsto (fun x=>conj (clock (-q) x*U x)) (𝓝[>] 0) (𝓝 (conj Ub)):=by
    simpa only [one_mul,Function.comp_def] using Complex.continuous_conj.continuousAt.tendsto.comp B
  have D: Tendsto (fun x=> -(clock (-q) x*S x)) (𝓝[>] 0) (𝓝 0):=by
    simpa only [one_mul,mul_zero,neg_zero] using (A.mul S0).neg
  simpa only [workC,canonical,mul_zero] using C.mul D
theorem actual_horizon_balance {q:ℂ}{k:ℝ}{U S:ℝ→ℂ}(J:Compact q k U S){Uh Dh:ℂ}
    (U0:Tendsto U (𝓝[<] (1:ℝ)) (𝓝 Uh))
    (D0:Tendsto (deriv U) (𝓝[<] (1:ℝ)) (𝓝 Dh)):
    Tendsto S (𝓝[<] (1:ℝ)) (𝓝 (q*Uh)):=by
  have X:Tendsto (fun x:ℝ=>(x:ℂ)^3) (𝓝[<] 1) (𝓝 1):=by
    have P:ContinuousAt (fun x:ℝ=>(x:ℂ)^3) 1:=by fun_prop
    simpa using P.tendsto.mono_left (show 𝓝[<] (1:ℝ)≤𝓝 1 from nhdsWithin_le_nhds)
  have F:Tendsto (fun x:ℝ=>(black x:ℂ)) (𝓝[<] 1) (𝓝 0):=by
    simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp black_horizon
  have B:=X.mul ((U0.const_mul q).sub (F.mul D0))
  simp only [zero_mul,sub_zero,one_mul] at B
  apply B.congr'
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num:(0:ℝ)<1))] with x hx xp
  exact (J x ⟨xp,hx⟩).1.symm
theorem actual_regular_UHP_horizon {q:ℂ}(qp:0<q.re){k:ℝ}{U S:ℝ→ℂ}(J:Compact q k U S){Uh Dh:ℂ}
    (U0:Tendsto U (𝓝[<] (1:ℝ)) (𝓝 Uh))(D0:Tendsto (deriv U) (𝓝[<] (1:ℝ)) (𝓝 Dh)):
    Tendsto (fun x=>workC (canonical q U S x)) (𝓝[<] (1:ℝ)) (𝓝 0):=by
  have C:=clock_inverse_decay qp
  have A:Tendsto (fun x=>clock (-q) x*U x) (𝓝[<] (1:ℝ)) (𝓝 0):=by
    simpa only [zero_mul] using C.mul U0
  have B:Tendsto (fun x=> -(clock (-q) x*S x)) (𝓝[<] (1:ℝ)) (𝓝 0):=by
    simpa only [zero_mul,neg_zero] using (C.mul (actual_horizon_balance J U0 D0)).neg
  have D:Tendsto (fun x=>conj (clock (-q) x*U x)) (𝓝[<] (1:ℝ)) (𝓝 0):=by
    simpa [Function.comp_def] using Complex.continuous_conj.continuousAt.tendsto.comp A
  simpa only [workC,canonical,mul_zero] using D.mul B
theorem actual_real_vector_work {q:ℂ}(hq:q.re=0)(U S:ℝ→ℂ)(x:ℝ):
    workC (canonical q U S x)= -(conj (U x)*S x):=by
  unfold workC canonical
  rw [map_mul]
  calc _= -(conj (clock (-q) x)*clock (-q) x)*(conj (U x)*S x):=by ring
    _=_:=by rw [clock_phase_sq hq,neg_one_mul]
theorem actual_real_vector_horizon {q:ℂ}(hq:q.re=0){k:ℝ}{U S:ℝ→ℂ}(J:Compact q k U S){Uh Dh:ℂ}
    (U0:Tendsto U (𝓝[<] (1:ℝ)) (𝓝 Uh))(D0:Tendsto (deriv U) (𝓝[<] (1:ℝ)) (𝓝 Dh)):
    Tendsto (fun x=>workC (canonical q U S x)) (𝓝[<] (1:ℝ)) (𝓝 (-q*(Euclidean.absSq Uh:ℂ))):=by
  have C:Tendsto (fun x=>conj (U x)) (𝓝[<] (1:ℝ)) (𝓝 (conj Uh)):=
    Complex.continuous_conj.continuousAt.tendsto.comp U0
  have D:-(conj Uh*(q*Uh))= -q*(Euclidean.absSq Uh:ℂ):=by rw [←General.conj_sq];ring
  have A:=(C.mul (actual_horizon_balance J U0 D0)).neg
  rw [D] at A
  exact A.congr (fun x=>(actual_real_vector_work hq U S x).symm)
theorem no_physical_vector_growth {q:ℂ}(qp:0<q.re){k:ℝ}{V X:ℝ→ℂ}(J:Original q k V X)
    (S:NoMetricSource V X){Ub Uh Dh:ℂ}
    (U0:Tendsto (Q V) (𝓝[>] (0:ℝ)) (𝓝 Ub))
    (U1:Tendsto (Q V) (𝓝[<] (1:ℝ)) (𝓝 Uh))
    (D1:Tendsto (deriv (Q V)) (𝓝[<] (1:ℝ)) (𝓝 Dh)):
    ∀x∈exterior,canonical q (Q V) (E q k V X) x=0:=by
  have C:=actual_compact_from_Einstein J
  exact no_growing_vector qp C (actual_UV_work U0 (actual_UV_metric_source S))
    (actual_regular_UHP_horizon qp C U1 D1)
theorem no_physical_vector_real_mode {q:ℂ}(hq:q.re=0)(qn:q.im≠0){k:ℝ}{V X:ℝ→ℂ}(J:Original q k V X)
    (S:NoMetricSource V X){Ub Uh Dh:ℂ}(nonzero:Uh≠0)
    (U0:Tendsto (Q V) (𝓝[>] (0:ℝ)) (𝓝 Ub))
    (U1:Tendsto (Q V) (𝓝[<] (1:ℝ)) (𝓝 Uh))
    (D1:Tendsto (deriv (Q V)) (𝓝[<] (1:ℝ)) (𝓝 Dh)):False:=by
  let W:=canonical q (Q V) (E q k V X)
  have C:=actual_compact_from_Einstein J
  have UV:Tendsto (fun x=>(workC (W x)).im) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    simpa [Function.comp_def] using Complex.continuous_im.continuousAt.tendsto.comp
      (actual_UV_work U0 (actual_UV_metric_source S))
  have IR:Tendsto (fun x=>(workC (W x)).im) (𝓝[<] (1:ℝ)) (𝓝 (-q.im*Euclidean.absSq Uh)):=by
    have F:=Complex.continuous_im.continuousAt.tendsto.comp (actual_real_vector_horizon hq C U1 D1)
    simpa [Function.comp_def,Complex.mul_im] using F
  have P:(1/2:ℝ)∈exterior:=by constructor <;>norm_num
  have B:Tendsto (fun x=>(workC (W x)).im) (𝓝[>] (0:ℝ)) (𝓝 ((workC (W (1/2))).im)):=by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num:(0:ℝ)<1))] with x xp hx
    exact actual_vector_real_flux hq C P ⟨xp,hx⟩
  have D:Tendsto (fun x=>(workC (W x)).im) (𝓝[<] (1:ℝ)) (𝓝 ((workC (W (1/2))).im)):=by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num:(0:ℝ)<1))] with x hx xp
    exact actual_vector_real_flux hq C P ⟨xp,hx⟩
  have P0:=tendsto_nhds_unique B UV
  have P1:=tendsto_nhds_unique D IR
  rw [P0] at P1
  exact nonzero (Euclidean.absSq_eq_zero ((mul_eq_zero.mp P1.symm).resolve_left (neg_ne_zero.mpr qn)))
#print axioms no_physical_vector_growth
#print axioms no_physical_vector_real_mode
end AdS5CFT4.Gauge.VectorFull
