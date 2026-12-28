import AdS5CFT4.Gauge.MarginalFGAngular
/-! The actual quadratic bulk scalar action density, including
the genuine inverse-density matrix rather than a fitted
counterterm. Each first divided limit is taken from actual
field derivatives and determinant. The log coefficient is
z times the density after the leading power divergence. -/
noncomputable section
namespace AdS5CFT4.Gauge.MarginalFG
open Real Filter Set Matrix Finset
open AdS5CFT4.Gauge.GravitonCubic (I M vol inv)
open scoped BigOperators Topology
def pField(s a b ell:I→ℝ)(z:ℝ)(i:I):ℝ:=profile (s i) (a i) (b i) (ell i) z
def dot(p q:I→ℝ):ℝ:=∑i,p i*q i
def bilinear(A:M)(p q:I→ℝ):ℝ:=∑i,∑j,p i*A i j*q j
def angularDensity(Ric:M)(s a b ell:I→ℝ)(z:ℝ):ℝ:=
    ∑i,∑j,pField s a b ell z i*inverseDensity Ric (z^2) i j*pField s a b ell z j
def actionDensity(Ric:M)(s a b ell:ℝ)(p pa pb pe:I→ℝ)(z:ℝ):ℝ:=
    (vol (H Ric) (z^2)*(deriv (profile s a b ell) z)^2+angularDensity Ric p pa pb pe z)/z^3
theorem square_tendsto_pos:Tendsto (fun z:ℝ=>z^2) (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)):=by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · simpa using ((tendsto_id:Tendsto (fun z:ℝ=>z) (𝓝 0) (𝓝 0)).pow 2).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with z zp
    exact pow_pos (show 0<z from zp) 2
theorem plain_square_limit:Tendsto (fun z:ℝ=>z^2) (𝓝[>] (0:ℝ)) (𝓝 0):=
  square_tendsto_pos.mono_right nhdsWithin_le_nhds
theorem actual_p_divided_limit(s a b ell:I→ℝ)(i:I):
    Tendsto (fun z=>(pField s a b ell z i-s i)/z^2) (𝓝[>] (0:ℝ)) (𝓝 (a i)):=by
  have L:=((plain_square_limit.const_mul (b i)).add (z2_log_zero.const_mul (ell i))).const_add (a i)
  simp only [mul_zero,add_zero,zero_add] at L
  apply L.congr'
  filter_upwards [self_mem_nhdsWithin] with z zp
  have zp0:0<z:=zp
  unfold pField profile
  field_simp [zp0.ne']
  <;>ring
theorem actual_p_limit(s a b ell:I→ℝ)(i:I):
    Tendsto (fun z=>pField s a b ell z i) (𝓝[>] (0:ℝ)) (𝓝 (s i)):=by
  have L:=((actual_p_divided_limit s a b ell i).mul plain_square_limit).add_const (s i)
  simp only [mul_zero,zero_add] at L
  apply L.congr'
  filter_upwards [self_mem_nhdsWithin] with z zp
  have zp0:0<z:=zp
  field_simp [zp0.ne']
  ring
theorem actual_weight_divided_limit(Ric:M)(i j:I):
    Tendsto (fun z=>(inverseDensity Ric (z^2) i j-(1:M) i j)/z^2) (𝓝[>] (0:ℝ)) (𝓝 (W2 Ric i j)):=
  (actual_density_limit Ric i j).comp square_tendsto_pos
theorem actual_weight_limit(Ric:M)(i j:I):
    Tendsto (fun z=>inverseDensity Ric (z^2) i j) (𝓝[>] (0:ℝ)) (𝓝 ((1:M) i j)):=by
  have D:ContinuousAt (fun t=>inverseDensity Ric t i j) 0:=(true_inverse_density_jet Ric i j).continuousAt
  simpa [inverseDensity,Function.comp_def] using D.tendsto.comp plain_square_limit
theorem angular_divided_term(Ric:M)(p pa pb pe:I→ℝ)(i j:I):
    Tendsto (fun z=>(pField p pa pb pe z i*inverseDensity Ric (z^2) i j*pField p pa pb pe z j-
       p i*(1:M) i j*p j)/z^2) (𝓝[>] (0:ℝ))
      (𝓝 (pa i*(1:M) i j*p j+p i*W2 Ric i j*p j+p i*(1:M) i j*pa j)):=by
  have A:=( (actual_p_divided_limit p pa pb pe i).mul (actual_weight_limit Ric i j)).mul
    (actual_p_limit p pa pb pe j)
  have B:=((actual_weight_divided_limit Ric i j).const_mul (p i)).mul (actual_p_limit p pa pb pe j)
  have C:=(actual_p_divided_limit p pa pb pe j).const_mul (p i*(1:M) i j)
  apply ((A.add B).add C).congr'
  filter_upwards [self_mem_nhdsWithin] with z zp
  have zp0:0<z:=zp
  field_simp [zp0.ne']
  <;>ring
theorem bilinear_one(p q:I→ℝ):bilinear (1:M) p q=dot p q:=by simp [bilinear,dot,Matrix.one_apply]
theorem dot_symm(p q:I→ℝ):dot p q=dot q p:=by unfold dot;apply sum_congr rfl;intro i _;ring
theorem actual_angular_log(Ric:M)(p pa pb pe:I→ℝ):
    Tendsto (fun z=>(angularDensity Ric p pa pb pe z-dot p p)/z^2) (𝓝[>] (0:ℝ))
      (𝓝 (2*dot p pa+bilinear (W2 Ric) p p)):=by
  have A:=tendsto_finsetSum (univ:Finset I) (fun i _=>tendsto_finsetSum (univ:Finset I)
    (fun j _=>angular_divided_term Ric p pa pb pe i j))
  have E:(∑i:I,∑j:I,(pa i*(1:M) i j*p j+p i*W2 Ric i j*p j+p i*(1:M) i j*pa j))=
      2*dot p pa+bilinear (W2 Ric) p p:=by
    simp only [Finset.sum_add_distrib]
    change bilinear (1:M) pa p+bilinear (W2 Ric) p p+bilinear (1:M) p pa=_
    rw [bilinear_one,bilinear_one,dot_symm pa p]
    ring
  rw [E] at A
  apply A.congr
  intro z
  unfold angularDensity
  rw [←bilinear_one p p]
  change (∑i:I,∑j:I,(pField p pa pb pe z i*inverseDensity Ric (z^2) i j*pField p pa pb pe z j-p i*(1:M) i j*p j)/z^2)=_
  unfold bilinear
  simp_rw [←Finset.sum_div,Finset.sum_sub_distrib]
theorem actual_radial_log(Ric:M)(s a b ell:ℝ):
    Tendsto (fun z=>vol (H Ric) (z^2)*(deriv (profile s a b ell) z/z)^2)
    (𝓝[>] (0:ℝ)) (𝓝 (4*a^2)):=by
  have A:=(true_vol_jet Ric).continuousAt.tendsto.comp plain_square_limit
  rw [AdS5CFT4.Gauge.GravitonCubic.vol_zero] at A
  have D:=((plain_square_limit.const_mul (4*b+ell)).add (z2_log_zero.const_mul (4*ell))).const_add (2*a)
  simp only [mul_zero,zero_add,add_zero] at D
  have B:Tendsto (fun z=>deriv (profile s a b ell) z/z) (𝓝[>] (0:ℝ)) (𝓝 (2*a)):=by
    apply D.congr'
    filter_upwards [self_mem_nhdsWithin] with z zp
    have zp0:0<z:=zp
    rw [(actual_profile_jet zp0 s a b ell).deriv]
    unfold radialD
    field_simp [zp0.ne']
  have K:1*(2*a)^2=4*a^2:=by ring
  simpa only [K,Function.comp_def] using A.mul (B.pow 2)
theorem actual_quadratic_action_log(Ric:M)(s a b ell:ℝ)(p pa pb pe:I→ℝ):
    Tendsto (fun z=>z*(actionDensity Ric s a b ell p pa pb pe z-dot p p/z^3))
      (𝓝[>] (0:ℝ)) (𝓝 (4*a^2+2*dot p pa+bilinear (W2 Ric) p p)):=by
  have T:=(actual_radial_log Ric s a b ell).add (actual_angular_log Ric p pa pb pe)
  rw [←add_assoc] at T
  apply T.congr'
  filter_upwards [self_mem_nhdsWithin] with z zp
  have zp0:0<z:=zp
  unfold actionDensity
  field_simp [zp0.ne']
  <;>ring
#print axioms actual_angular_log
#print axioms actual_quadratic_action_log
end AdS5CFT4.Gauge.MarginalFG
