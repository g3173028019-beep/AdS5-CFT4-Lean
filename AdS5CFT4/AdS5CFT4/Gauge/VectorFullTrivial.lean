import AdS5CFT4.Gauge.VectorFullBoundary
/-! Recover the original radial-gauge metric potentials, not merely
the master charge. At Re q>0 the zero canonical pair forces Av' =0;
a zero boundary metric source removes its constant, and E=0 fixes
Ax at nonzero momentum. Standard finite normalizable charge is
precisely the derivative coefficient of the original r⁻⁴ metric. -/
noncomputable section
namespace AdS5CFT4.Gauge.VectorFull
open Real Complex Set Filter
open AdS5CFT4.Gauge.ShearSpectral.RealFrequency (exterior)
open AdS5CFT4.Gauge.TensorMomentum (clock)
open scoped Topology
theorem canonical_zero_fields {q:ℂ}{U S:ℝ→ℂ}{x:ℝ}(Z:canonical q U S x=0):
    U x=0∧S x=0:=by
  have E:clock (-q) x≠0:=by unfold clock;exact Complex.exp_ne_zero _
  have F:clock (-q) x*U x=0:=congrArg Prod.fst Z
  have J: -(clock (-q) x*S x)=0:=congrArg Prod.snd Z
  exact ⟨(mul_eq_zero.mp F).resolve_left E,(mul_eq_zero.mp (neg_eq_zero.mp J)).resolve_left E⟩
theorem actual_zero_metric_potential {q:ℂ}(qn:q≠0){k:ℝ}(kn:k≠0){V X:ℝ→ℂ}(O:Original q k V X)
    (S:NoMetricSource V X)(Z0:∀x∈exterior,canonical q (Q V) (E q k V X) x=0):
    ∀r>1,V r=0∧X r=0:=by
  have G(r:ℝ)(rp:1<r):deriv V r=0∧efield q k V X r=0:=by
    have rp0:0<r:=by linarith
    have x:1/r∈exterior:=⟨by positivity, (div_lt_iff₀ (by linarith:0<r)).mpr (by simpa using rp)⟩
    have P:=canonical_zero_fields (Z0 (1/r) x)
    have Er:1/(1/r)=r:=by field_simp [show r≠0 by linarith]
    unfold Q E at P
    unfold charge at P
    rw [Er] at P
    have nz:(Z r:ℂ)≠0:=ofReal_ne_zero.mpr (by unfold Z;positivity)
    refine ⟨?_,?_⟩
    · exact (mul_eq_zero.mp P.1).resolve_left nz
    · exact (mul_eq_zero.mp P.2).resolve_left (ofReal_ne_zero.mpr kn)
  have D:DifferentiableOn ℝ V (Ioi 1):=fun r rp=>(O r rp).1.differentiableAt.differentiableWithinAt
  obtain ⟨c,C⟩:=isOpen_Ioi.exists_is_const_of_deriv_eq_zero
    (convex_Ioi (1:ℝ)).isPreconnected D (fun r rp=>(G r rp).1)
  have L:Tendsto (fun x=>V (1/x)) (𝓝[>] (0:ℝ)) (𝓝 c):=by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num:(0:ℝ)<1))] with x xp xu
    have R:1<1/x:=(lt_div_iff₀ xp).mpr (by simpa using xu)
    exact (C (1/x) R).symm
  have c0:=tendsto_nhds_unique L S.1
  intro r rp
  have Vr:=C r rp
  rw [c0] at Vr
  have e: q*X r+(k:ℂ)*V r=0:=(G r rp).2
  rw [Vr,mul_zero,add_zero] at e
  exact ⟨Vr,(mul_eq_zero.mp e).resolve_left qn⟩
theorem no_growing_original_metric {q:ℂ}(qp:0<q.re){k:ℝ}(kn:k≠0){V X:ℝ→ℂ}(J:Original q k V X)
    (S:NoMetricSource V X){Ub Uh Dh:ℂ}
    (U0:Tendsto (Q V) (𝓝[>] (0:ℝ)) (𝓝 Ub))
    (U1:Tendsto (Q V) (𝓝[<] (1:ℝ)) (𝓝 Uh))
    (D1:Tendsto (deriv (Q V)) (𝓝[<] (1:ℝ)) (𝓝 Dh)):
    ∀r>1,V r=0∧X r=0:=by
  have qn:q≠0:=by intro h;rw [h,zero_re] at qp;exact (lt_irrefl 0) qp
  exact actual_zero_metric_potential qn kn J S (no_physical_vector_growth qp J S U0 U1 D1)
theorem actual_normalizable_charge {V:ℝ→ℂ}{v4:ℂ}
    (D:Tendsto (fun x:ℝ=>deriv V (1/x)/(x:ℂ)^5) (𝓝[>] (0:ℝ)) (𝓝 (-4*v4))):
    Tendsto (Q V) (𝓝[>] (0:ℝ)) (𝓝 (-4*v4)):=by
  apply D.congr'
  filter_upwards [self_mem_nhdsWithin] with x xp
  have x0:(x:ℂ)≠0:=ofReal_ne_zero.mpr (ne_of_gt (show 0<x from xp))
  unfold Q charge Z
  push_cast
  field_simp [x0]
#print axioms actual_zero_metric_potential
#print axioms no_growing_original_metric
#print axioms actual_normalizable_charge
end AdS5CFT4.Gauge.VectorFull
