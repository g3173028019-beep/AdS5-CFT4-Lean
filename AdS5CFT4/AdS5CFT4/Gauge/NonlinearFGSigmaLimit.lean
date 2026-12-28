import AdS5CFT4.Gauge.NonlinearFGLogMetric
import AdS5CFT4.Gauge.NonlinearFGTauSource
/-! Genuine leading normalized sigma-model terms. In the
actual FG inverse metric the tangential contraction tends
to the original source scalar gradients and the radial
contribution vanishes at leading KG order. Conversely
R_{zz} sees the actual nonzero radial normalizable coefficient
quadratic source at order z². No independent arbitrary
stress jet is stipulated. -/
noncomputable section
namespace AdS5CFT4.Gauge.NonlinearFG
open Real Matrix Filter Set Finset
open AdS5CFT4.Gauge.GravitonCubic (I M)
open AdS5CFT4.Gauge.MarginalFG
open scoped BigOperators Topology
structure RadialScalar where
  s:ℝ
  a:ℝ
  b:ℝ
  ell:ℝ
  p:I→ℝ
  pa:I→ℝ
  pb:I→ℝ
  pe:I→ℝ
def scalar(u:RadialScalar)(z:ℝ):ℝ:=profile u.s u.a u.b u.ell z
def scalarGrad(u:RadialScalar)(z:ℝ)(i:I):ℝ:=pField u.p u.pa u.pb u.pe z i
theorem scalar_limit(u:RadialScalar):Tendsto (scalar u) (𝓝[>] (0:ℝ)) (𝓝 u.s):=by
  exact actual_p_limit (fun _=>u.s) (fun _=>u.a) (fun _=>u.b) (fun _=>u.ell) (0:I)
theorem radial_scalar_slope(u:RadialScalar):
    Tendsto (fun z=>deriv (scalar u) z/z) (𝓝[>] (0:ℝ)) (𝓝 (2*u.a)):=by
  have T:=((plain_square_limit.const_mul (4*u.b+u.ell)).add
    (z2_log_zero.const_mul (4*u.ell))).const_add (2*u.a)
  simp only [mul_zero,zero_add,add_zero] at T
  apply T.congr'
  filter_upwards [self_mem_nhdsWithin] with z zp
  have zp0:0<z:=zp
  unfold scalar
  rw [(actual_profile_jet zp0 u.s u.a u.b u.ell).deriv]
  unfold radialD
  field_simp [zp0.ne']
theorem radial_scalar_deriv(u:RadialScalar):
    Tendsto (deriv (scalar u)) (𝓝[>] (0:ℝ)) (𝓝 0):=by
  have Z:Tendsto (fun z:ℝ=>z) (𝓝[>] (0:ℝ)) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
  have T:=(radial_scalar_slope u).mul Z
  simp only [mul_zero] at T
  apply T.congr'
  filter_upwards [self_mem_nhdsWithin] with z zp
  have zp0:0<z:=zp
  field_simp [zp0.ne']
def normalizedGrad(h k ell:M)(u v:RadialScalar)(z:ℝ):ℝ:=
    deriv (scalar u) z*deriv (scalar v) z+
    ∑i:I,∑j:I,gInv h k ell z i j*scalarGrad u z i*scalarGrad v z j
theorem actual_normalized_kinetic(h k ell:M)(u v:RadialScalar):
    Tendsto (normalizedGrad h k ell u v) (𝓝[>] (0:ℝ)) (𝓝 (dot u.p v.p)):=by
  have G(i j:I):Tendsto (fun z=>gInv h k ell z i j) (𝓝[>] (0:ℝ)) (𝓝 ((1:M) i j)):=
    tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (gInv_limit h k ell) i) j
  have U(i:I):Tendsto (fun z=>scalarGrad u z i) (𝓝[>] (0:ℝ)) (𝓝 (u.p i)):=
    actual_p_limit u.p u.pa u.pb u.pe i
  have V(i:I):Tendsto (fun z=>scalarGrad v z i) (𝓝[>] (0:ℝ)) (𝓝 (v.p i)):=
    actual_p_limit v.p v.pa v.pb v.pe i
  have L:=tendsto_finsetSum (univ:Finset I) (fun i _=>tendsto_finsetSum (univ:Finset I)
    (fun j _=>((G i j).mul (U i)).mul (V j)))
  have T:=((radial_scalar_deriv u).mul (radial_scalar_deriv v)).add L
  unfold normalizedGrad
  simpa [dot,Matrix.one_apply] using T
def radialMatter(u v:RadialScalar)(z:ℝ):ℝ:=
    ((deriv (scalar u) z/z)^2+(deriv (scalar v) z/z)^2)/(2*(scalar v z)^2)
theorem actual_radial_matter {u v:RadialScalar}(vp:0<v.s):
    Tendsto (radialMatter u v) (𝓝[>] (0:ℝ)) (𝓝 (2*(u.a^2+v.a^2)/v.s^2)):=by
  have N:=((radial_scalar_slope u).pow 2).add ((radial_scalar_slope v).pow 2)
  have D:=((scalar_limit v).pow 2).const_mul 2
  have T:=N.div D (by positivity : (2*v.s^2)≠0)
  convert T using 1
  · funext z;unfold radialMatter;rw [Pi.div_apply]
  · congr 1;field_simp [vp.ne'] <;>ring
def sigmaTermA(h k ell:M)(u v:RadialScalar)(z:ℝ):ℝ:= -2*normalizedGrad h k ell u v z/scalar v z
def sigmaTermB(h k ell:M)(u v:RadialScalar)(z:ℝ):ℝ:=
   (normalizedGrad h k ell u u z-normalizedGrad h k ell v v z)/scalar v z
theorem actual_nonlinear_sigma_leading(h k ell:M){u v:RadialScalar}(vp:0<v.s):
    Tendsto (sigmaTermA h k ell u v) (𝓝[>] (0:ℝ)) (𝓝 (-2*dot u.p v.p/v.s))∧
    Tendsto (sigmaTermB h k ell u v) (𝓝[>] (0:ℝ)) (𝓝 ((dot u.p u.p-dot v.p v.p)/v.s)):=by
  exact ⟨((actual_normalized_kinetic h k ell u v).const_mul (-2)).div (scalar_limit v) vp.ne',
    ((actual_normalized_kinetic h k ell u u).sub (actual_normalized_kinetic h k ell v v)).div
      (scalar_limit v) vp.ne'⟩
theorem actual_normalized_radial_laplace(u:RadialScalar)(w:ℝ):
    Tendsto (fun z=>z^3*deriv (flux u.a u.b u.ell w) z) (𝓝[>] (0:ℝ)) (𝓝 (-4*u.a)):=by
  have A:=(actual_subleading_radial u.a u.b u.ell w).mul plain_square_limit
  have T:=A.sub_const (4*u.a)
  simp at T
  have T0:Tendsto (fun x=>x*(deriv (flux u.a u.b u.ell w) x+4*u.a/x^3)*x^2-4*u.a) (𝓝[>] (0:ℝ)) (𝓝 (-4*u.a)):=by simpa only [neg_mul] using T
  apply T0.congr'
  filter_upwards [self_mem_nhdsWithin] with z zp
  have zp0:0<z:=zp
  field_simp [zp0.ne']
  <;>ring
/-- Suppose the actual normalized Laplacians have their displayed
FG limits and the actual nonlinear target equations vanish
up to a controlled remainder. These forces the true target
tension/4 radial coefficients, not separate independent data. -/
theorem actual_sigma_coefficient_limits(h k ell:M){u v:RadialScalar}(vp:0<v.s)
    (LA LB:ℝ→ℝ)(dA dB:ℝ)
    (A:Tendsto LA (𝓝[>] (0:ℝ)) (𝓝 (-4*u.a+dA)))
    (B:Tendsto LB (𝓝[>] (0:ℝ)) (𝓝 (-4*v.a+dB)))
    (Ea:∀ᶠ z in 𝓝[>] (0:ℝ),LA z+sigmaTermA h k ell u v z=0)
    (Eb:∀ᶠ z in 𝓝[>] (0:ℝ),LB z+sigmaTermB h k ell u v z=0):
    u.a=tensionA v.s dA u.p v.p/4∧v.a=tensionB v.s dB u.p v.p/4:=by
  have ⟨U,V⟩:=actual_nonlinear_sigma_leading h k ell (u:=u) vp
  have A0:Tendsto (fun z=>LA z+sigmaTermA h k ell u v z) (𝓝[>] 0) (𝓝 0):=
    tendsto_const_nhds.congr' (Ea.mono (fun z e=>e.symm))
  have B0:Tendsto (fun z=>LB z+sigmaTermB h k ell u v z) (𝓝[>] 0) (𝓝 0):=
    tendsto_const_nhds.congr' (Eb.mono (fun z e=>e.symm))
  have P:=tendsto_nhds_unique (A.add U) A0
  have Q:=tendsto_nhds_unique (B.add V) B0
  unfold tensionA tensionB
  constructor
  · linear_combination -P/4
  · linear_combination -Q/4
#print axioms actual_normalized_kinetic
#print axioms actual_radial_matter
#print axioms actual_sigma_coefficient_limits
end AdS5CFT4.Gauge.NonlinearFG
