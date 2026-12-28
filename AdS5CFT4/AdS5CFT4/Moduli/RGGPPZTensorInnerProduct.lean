import AdS5CFT4.Moduli.RGGPPZTensorRadial
/-! Genuine pulled-back Sturm–Liouville norm and orthogonality.
No assumption that the auxiliary massless radial equation has a
physical scalar multiplet. The weight is that of the actual tensor
kinetic action after the GPPZ warp-factor change of coordinates. -/
noncomputable section
namespace AdS5CFT4.Moduli.RGWall.GPPZ.Tensor
open Real Set Filter MeasureTheory Polynomial
open scoped Topology Interval
def weight(v:ℝ):ℝ:=v*(1-v)^2
def jweight(v:ℝ):ℝ:=v^2*(1-v)^3
def lam(n:ℕ):ℝ:=(n:ℝ)*(n+4)
def flux(n:ℕ)(v:ℝ):ℝ:=jweight v*(p n).derivative.eval v
theorem flux_jet(n:ℕ)(v:ℝ):
    HasDerivAt (flux n) (-lam n*weight v*(p n).eval v) v:=by
  have h:=((((hasDerivAt_id v).pow 2).fun_mul (((hasDerivAt_id v).const_sub 1).pow 3)).fun_mul ((p n).derivative.hasDerivAt v))
  apply h.congr_deriv
  unfold lam weight;simp only [id_eq,Pi.pow_apply]
  linear_combination v*(1-v)^2*actual_poly_equation n v
def wronskian(n m:ℕ)(v:ℝ):ℝ:=flux n v*(p m).eval v-(p n).eval v*flux m v
theorem wronskian_jet(n m:ℕ)(v:ℝ):
    HasDerivAt (wronskian n m) ((lam m-lam n)*(weight v*(p n).eval v*(p m).eval v)) v:=by
  apply (((flux_jet n v).fun_mul ((p m).hasDerivAt v)).fun_sub (((p n).hasDerivAt v).fun_mul (flux_jet m v))).congr_deriv
  unfold flux;ring
theorem orthogonality {n m:ℕ}(ne:n≠m):
    (∫v in (0:ℝ)..1,weight v*(p n).eval v*(p m).eval v)=0:=by
  have C:Continuous (fun v=>weight v*(p n).eval v*(p m).eval v):=by unfold weight;fun_prop
  have h:=intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _=>wronskian_jet n m v)
    ((C.const_mul (lam m-lam n)).intervalIntegrable 0 1)
  rw [intervalIntegral.integral_const_mul] at h
  simp [wronskian,flux,jweight] at h
  have nz:lam m-lam n≠0:=by
    intro eq
    have e:(m:ℝ)≠n:=by exact_mod_cast ne.symm
    have p:0<(m:ℝ)+n+4:=by positivity
    have fact:((m:ℝ)-n)*((m:ℝ)+n+4)=0:=by unfold lam at eq;linear_combination eq
    exact e (sub_eq_zero.mp ((mul_eq_zero.mp fact).resolve_right p.ne'))
  exact h.resolve_left nz
theorem norm_positive {L:ℝ}(lp:0<L)(n:ℕ):
    0<∫v in (0:ℝ)..1,normDensity n L v:=by
  have C:Continuous (normDensity n L):=by unfold normDensity;fun_prop
  apply intervalIntegral.integral_pos zero_lt_one C.continuousOn
  · intro v hv;unfold normDensity;positivity [hv.1,lp,hv.2]
  · have cc:Continuous (fun v:ℝ=>(p n).eval v):=by fun_prop
    have e:∀ᶠ v in 𝓝 (0:ℝ),0<(p n).eval v:=by
      apply cc.continuousAt (x:=0) |>.tendsto.eventually
      rw [p_eval0];exact eventually_gt_nhds zero_lt_one
    obtain ⟨ε,ep,ee⟩:=Metric.eventually_nhds_iff.mp e
    let v:=min (ε/2) (1/2)
    have vp:0<v:=lt_min (by positivity) (by norm_num)
    have vl:v<1:=by dsimp [v];have :=min_le_right (ε/2) (1/2:ℝ);linarith
    have ve:v<ε:=by dsimp [v];have :=min_le_left (ε/2) (1/2:ℝ);linarith
    have pv:=ee (show dist v 0<ε by rw [Real.dist_eq,sub_zero,abs_of_pos vp];exact ve)
    exact ⟨v,⟨vp.le,vl.le⟩,by unfold normDensity;positivity⟩
theorem measured_inner_density {L u:ℝ}(lp:0<L)(up:0<u)(n m:ℕ):
    exp (2*warp L u)*radial n L u*radial m L u=
      (L/2*weight (gap L u)*(p n).eval (gap L u)*(p m).eval (gap L u))*(2*Z L u^2/L):=by
  rw [(exp_warp lp up).2];unfold radial mode weight
  have e:1-gap L u=Z L u^2:=by unfold gap;ring
  rw [e];field_simp [lp.ne',(z_pos L u).ne'] <;>ring
theorem cutoff_inner {L a b:ℝ}(lp:0<L)(ap:0<a)(ab:a≤b)(n m:ℕ):
    (∫u in a..b,exp (2*warp L u)*radial n L u*radial m L u)=
      ∫v in gap L a..gap L b,L/2*weight v*(p n).eval v*(p m).eval v:=by
  have cf:Continuous (fun v=>L/2*weight v*(p n).eval v*(p m).eval v):=by unfold weight;fun_prop
  have cg:Continuous (fun u=>2*Z L u^2/L):=by unfold Z;fun_prop
  rw [←intervalIntegral.integral_comp_mul_deriv (fun u _=>gap_jet L u) cg.continuousOn cf]
  apply intervalIntegral.integral_congr;intro u hu
  rw [uIcc_of_le ab] at hu
  have au:a≤u:=hu.1
  exact measured_inner_density lp (lt_of_lt_of_le ap au) n m
#print axioms orthogonality
#print axioms norm_positive
#print axioms cutoff_inner
end AdS5CFT4.Moduli.RGWall.GPPZ.Tensor
