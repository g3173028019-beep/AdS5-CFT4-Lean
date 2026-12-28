import AdS5CFT4.Localization.MassRadialTowerNorm
/-! # Exact two-loop maximal-trace mixed response at every rank and depth
The normalized physical integrated correlator of PPR (2209.06639,
2.14 and 6.5) divides the mass Hessian by the original chiral norm
and by four. We take the true mass-dependent sphere orthogonalization
first; its mass Hessian is the checked original-expectation
covariance. The coupling variable is a=4Ns²=λ/(4π²).
The sign/ζ(5) and first nonplanar term refer to this convention.
The physical separated integrated Ward remains external to the
matrix theorem proved here.
-/
noncomputable section
open Real Filter
open scoped Topology
namespace AdS5CFT4.Localization.MassLocal
open MatrixStein TTStarRadialMeasure TTStarHankel

def maxCurvature(N n:ℕ)(s:ℝ):ℝ:=
  deriv (deriv (fun m↦localMoment
    (primary (lowerTower N n) (tower N n) s m*primary (lowerTower N n) (tower N n) s m) s m)) 0

def integratedMax(N n:ℕ)(s:ℝ):ℝ:=
  maxCurvature N n s/(4*h (shape N) n)

theorem max_curvature_read{N:ℕ}(N2:1<N)(n:ℕ)(s:ℝ):
    maxCurvature N n s=localCurvature (tower N n*tower N n) s:=
  (primary_actual_second (lowerTower N n) (tower N n) s (lowerTower_orthog N2 n s)
    (lowerTower_det N2 n s)).deriv

theorem h_positive{N:ℕ}(N2:1<N)(n:ℕ):0<h (shape N) n:=by
  unfold h
  positivity [rising_positive (shape_positive N2) n]

theorem maximal_second{N:ℕ}(N2:1<N)(n:ℕ):
    Tendsto (fun s:ℝ↦(integratedMax N n s-3*n*MassKernel.moment 3*(4*N*s^2))/(4*N*s^2)^2)
      (𝓝[≠] 0) (𝓝 (-(75/4)*(n:ℝ)*(ChiralQuadratic.d N+2*n)/(ChiralQuadratic.d N+2)*MassKernel.moment 5)):=by
  have N0:0<N:=by omega
  have H:(N:ℝ)≠0:=by exact_mod_cast N0.ne'
  have J:0<h (shape N) n:=h_positive N2 n
  have T:=((local_second_limit (tower N n)).div_const (64*(N:ℝ)^2*h (shape N) n))
  rw [tower_first_jet N2,tower_second_jet N2] at T
  have E:(-1200*(N:ℝ)^2*n*(ChiralQuadratic.d N+2*n)/(ChiralQuadratic.d N+2)*MassKernel.moment 5*h (shape N) n)/
      (64*(N:ℝ)^2*h (shape N) n)=-(75/4)*(n:ℝ)*(ChiralQuadratic.d N+2*n)/(ChiralQuadratic.d N+2)*MassKernel.moment 5:=by
    field_simp [H,J.ne']
    ring
  rw [E] at T
  apply T.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  unfold integratedMax
  rw [max_curvature_read N2]
  field_simp [H,J.ne',show s≠0 from hs] <;> ring

theorem maximal_first{N:ℕ}(N2:1<N)(n:ℕ):
    Tendsto (fun s:ℝ↦integratedMax N n s/(4*N*s^2)) (𝓝[≠] 0)
      (𝓝 (3*n*MassKernel.moment 3)):=by
  have N0:0<N:=by omega
  have H:(N:ℝ)≠0:=by exact_mod_cast N0.ne'
  have V:Tendsto (fun s:ℝ↦4*(N:ℝ)*s^2) (𝓝[≠] 0) (𝓝 0):=by
    have C:Continuous (fun s:ℝ↦4*(N:ℝ)*s^2):=by fun_prop
    simpa using (C.tendsto 0).mono_left nhdsWithin_le_nhds
  have C:Tendsto (fun _ :ℝ↦3*n*MassKernel.moment 3) (𝓝[≠] (0:ℝ)) (𝓝 (3*n*MassKernel.moment 3)):=tendsto_const_nhds
  have T:=((maximal_second N2 n).mul V).add C
  simp only [mul_zero,zero_add] at T
  apply T.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  field_simp [H,show s≠0 from hs]
  ring

/-- Relative two-loop coefficient, compared to depth one (charge two).
Its exact 1/N² correction is proved as a limit, not inferred from a fit. -/
def relative2(N n:ℕ):ℝ:=(n:ℝ)*((N:ℝ)^2-1+2*n)/((N:ℝ)^2+1)

theorem relative2_exact(N n:ℕ):relative2 N n=n+2*(n:ℝ)*(n-1)/((N:ℝ)^2+1):=by
  unfold relative2
  field_simp [show (N:ℝ)^2+1≠0 by positivity]
  ring

theorem first_nonplanar(n:ℕ):
    Tendsto (fun N:ℕ↦(N:ℝ)^2*(relative2 N n-n)) atTop
      (𝓝 (2*(n:ℝ)*(n-1))):=by
  have H:Tendsto (fun N:ℕ↦(N:ℝ)^2+1) atTop atTop:=by
    apply tendsto_atTop_mono (fun N↦by nlinarith only [sq_nonneg ((N:ℝ)-1/2)])
      (tendsto_natCast_atTop_atTop (R:=ℝ))
  have T:=tendsto_inv_atTop_zero.comp H
  have V:=((tendsto_const_nhds (x:=(1:ℝ))).sub T).const_mul (2*(n:ℝ)*(n-1))
  simp only [sub_zero,mul_one] at V
  apply V.congr'
  exact Eventually.of_forall (fun N↦by
    change 2*(n:ℝ)*(n-1)*(1-((N:ℝ)^2+1)⁻¹)=(N:ℝ)^2*(relative2 N n-n)
    rw [relative2_exact]
    field_simp [show (N:ℝ)^2+1≠0 by positivity]
    ring)

#print axioms maximal_first
#print axioms maximal_second
#print axioms first_nonplanar
end AdS5CFT4.Localization.MassLocal
