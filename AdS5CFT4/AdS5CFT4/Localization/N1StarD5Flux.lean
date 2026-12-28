import AdS5CFT4.Localization.N1StarVacuum
import AdS5CFT4.Localization.SphereWilsonGeometry
/-! # Wrapped D5 probe with actual induced magnetic Born–Infeld block
In the supplied string-frame D3 background Gparallel=H^{-1/2}η4,
Gperp=H^{1/2}δ6, take a round transverse sphere of physical radius R
and n monopole units Fθφ=n sinθ/2. The determinant, spatial integral,
induced D3 charge, WZ cancellation and large magnetic-flux expansion
are derived before adding the independent mass-induced G3 terms.
No nonlinear Polchinski–Strassler geometry is assumed or proved.
-/
noncomputable section
open Real Matrix MeasureTheory Filter Set
open scoped Topology Interval
namespace AdS5CFT4.Localization.N1StarD5Flux
def flux(n θ:ℝ):ℝ:=n/2*sin θ
def magnetic(α n:ℝ):ℝ:=Real.pi*α*n
def inducedMetric(H R θ:ℝ):Matrix (Fin 2) (Fin 2) ℝ:=
  !![sqrt H*R^2,0;0,sqrt H*R^2*sin θ^2]
def embed(R θ φ:ℝ):SphereWilsonGeometry.V3:=R • SphereWilsonGeometry.circle θ φ
def θTan(θ φ:ℝ):SphereWilsonGeometry.V3:=![cos θ*cos φ,cos θ*sin φ,-sin θ]
theorem actual_θ(R θ φ:ℝ):HasDerivAt (fun t↦embed R t φ) (R • θTan θ φ) θ:=by
  apply hasDerivAt_pi.mpr
  intro i;fin_cases i
  · simpa [embed,θTan,SphereWilsonGeometry.circle] using ((hasDerivAt_sin θ).mul_const (cos φ)).const_mul R
  · simpa [embed,θTan,SphereWilsonGeometry.circle] using ((hasDerivAt_sin θ).mul_const (sin φ)).const_mul R
  · simpa [embed,θTan,SphereWilsonGeometry.circle] using (hasDerivAt_cos θ).const_mul R
theorem actual_φ(R θ φ:ℝ):HasDerivAt (embed R θ) (R • SphereWilsonGeometry.tangent θ φ) φ:=
  (SphereWilsonGeometry.circle_derivative θ φ).const_smul R
def angularTangent(R θ φ:ℝ)(i:Fin 2):SphereWilsonGeometry.V3:=
  if i=0 then R • θTan θ φ else R • SphereWilsonGeometry.tangent θ φ
theorem true_metric(H R θ φ:ℝ):inducedMetric H R θ=
    fun i j↦sqrt H*SphereWilsonGeometry.dot (angularTangent R θ φ i) (angularTangent R θ φ j):=by
  have P:SphereWilsonGeometry.dot (θTan θ φ) (θTan θ φ)=1:=by
    simp [SphereWilsonGeometry.dot,θTan,Fin.sum_univ_succ]
    linear_combination (cos θ)^2*(sin_sq_add_cos_sq φ)+(sin_sq_add_cos_sq θ)
  have Q:SphereWilsonGeometry.dot (θTan θ φ) (SphereWilsonGeometry.tangent θ φ)=0:=by
    simp [SphereWilsonGeometry.dot,θTan,SphereWilsonGeometry.tangent,Fin.sum_univ_succ];ring
  have E(u v:SphereWilsonGeometry.V3):
    SphereWilsonGeometry.dot (R • u) (R • v)=R^2*SphereWilsonGeometry.dot u v:=by
    unfold SphereWilsonGeometry.dot
    rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro i _;simp;ring
  ext i j;fin_cases i <;>fin_cases j <;>
    simp [inducedMetric,angularTangent,E,P,Q,SphereWilsonGeometry.tangent_norm]
  · simp [SphereWilsonGeometry.dot,θTan,SphereWilsonGeometry.tangent,Fin.sum_univ_succ] <;> ring_nf <;> tauto
  · ring
def fullBlock(H R α n θ:ℝ):Matrix (Fin 2) (Fin 2) ℝ:=
  inducedMetric H R θ+!![0,2*Real.pi*α*flux n θ;-2*Real.pi*α*flux n θ,0]
def externalMetric(H:ℝ):Matrix (Fin 4) (Fin 4) ℝ:=
  diagonal (fun i:Fin 4↦ if i=0 then -((sqrt H)⁻¹) else (sqrt H)⁻¹)
theorem actual_angular_det{H:ℝ}(P:0≤H)(R α n θ:ℝ):
    (fullBlock H R α n θ).det=(H*R^4+(magnetic α n)^2)*sin θ^2:=by
  simp [fullBlock,inducedMetric,magnetic,flux,det_fin_two,Matrix.add_apply]
  nlinarith only [congrArg (fun h:ℝ↦h*R^4*sin θ^2) (sq_sqrt P)]
theorem actual_external_det{H:ℝ}(P:0<H):(externalMetric H).det= -(H⁻¹^2):=by
  have E:(sqrt H)⁻¹*(sqrt H)⁻¹=H⁻¹:=by rw [←mul_inv,←sq,sq_sqrt P.le]
  have T : (externalMetric H).det = -((sqrt H)⁻¹*(sqrt H)⁻¹)^2 := by
    rw [externalMetric,Matrix.det_diagonal,Fin.prod_univ_four]
    simp only [if_true,if_neg (by decide : (1:Fin 4)≠0),if_neg (by decide : (2:Fin 4)≠0),if_neg (by decide : (3:Fin 4)≠0)]
    ring
  rw [T,E]
def inducedDensity(H R α n θ:ℝ):ℝ:=sqrt (-(externalMetric H).det*(fullBlock H R α n θ).det)
theorem actual_density{H:ℝ}(P:0<H)(R α n:ℝ){θ:ℝ}(T0:0≤θ)(T1:θ≤Real.pi):
    inducedDensity H R α n θ=H⁻¹*sqrt (H*R^4+(magnetic α n)^2)*sin θ:=by
  rw [inducedDensity,actual_angular_det P.le,actual_external_det P,neg_neg,
    sqrt_mul (sq_nonneg _),sqrt_sq (inv_nonneg.mpr P.le),sqrt_mul (by positivity),
    sqrt_sq (sin_nonneg_of_nonneg_of_le_pi T0 T1)]
  ring
def angularFlux(n:ℝ):ℝ:=∫θ in (0:ℝ)..Real.pi,∫φ in (0:ℝ)..2*Real.pi,flux n θ
theorem actual_flux(n:ℝ):angularFlux n=2*Real.pi*n:=by
  unfold angularFlux flux
  simp only [intervalIntegral.integral_const,sub_zero,smul_eq_mul]
  rw [show (fun θ:ℝ↦2*Real.pi*(n/2*sin θ))=fun θ:ℝ↦(Real.pi*n)*sin θ by funext θ;ring,
    intervalIntegral.integral_const_mul,integral_sin,cos_zero,cos_pi]
  ring
def charge3(α:ℝ):ℝ:=(2*Real.pi)^(-3:ℤ)*α^(-2:ℤ)
def charge5(α:ℝ):ℝ:=(2*Real.pi)^(-5:ℤ)*α^(-3:ℤ)
theorem actual_D3_charge{α:ℝ}(A:0<α)(n:ℝ):
    charge5 α*(2*Real.pi*α)*angularFlux n=n*charge3 α:=by
  rw [actual_flux];unfold charge3 charge5
  norm_num [_root_.zpow_neg]
  field_simp [Real.pi_ne_zero,A.ne']
  <;>ring
def angularDBI(H R α n:ℝ):ℝ:=∫θ in (0:ℝ)..Real.pi,∫φ in (0:ℝ)..2*Real.pi,inducedDensity H R α n θ
theorem actual_DBI{H:ℝ}(P:0<H)(R α n:ℝ):
    angularDBI H R α n=4*Real.pi*H⁻¹*sqrt (H*R^4+(magnetic α n)^2):=by
  unfold angularDBI
  simp only [intervalIntegral.integral_const,sub_zero,smul_eq_mul]
  have E:(∫θ in (0:ℝ)..Real.pi,2*Real.pi*inducedDensity H R α n θ)=
      ∫θ in (0:ℝ)..Real.pi,((2*Real.pi*H⁻¹*sqrt (H*R^4+(magnetic α n)^2))*sin θ):=by
    apply intervalIntegral.integral_congr
    intro θ T
    rw [uIcc_of_le Real.pi_pos.le] at T
    dsimp only;rw [actual_density P R α n T.1 T.2];ring
  rw [E,intervalIntegral.integral_const_mul,integral_sin,cos_zero,cos_pi]
  ring
/-- Supplied standard D3 C4 gauge on the probe, oriented for positive D3 charge. -/
def inducedWZ(H α n:ℝ):ℝ:=H⁻¹*(2*Real.pi*α)*angularFlux n
def probeEnergy(H R α n g:ℝ):ℝ:=charge5 α/g*(angularDBI H R α n-inducedWZ H α n)
theorem actual_cancelled{H α n:ℝ}(P:0<H)(A:0<α)(N:0<n)(R g:ℝ):
    probeEnergy H R α n g=4*Real.pi*charge5 α/g*R^4/
      (sqrt (H*R^4+(magnetic α n)^2)+magnetic α n):=by
  have B:0 < magnetic α n:=by unfold magnetic;positivity
  have H0:0≤ H*R^4+(magnetic α n)^2:=by positivity
  have S:sqrt (H*R^4+(magnetic α n)^2)^2=H*R^4+(magnetic α n)^2:=sq_sqrt H0
  have T:0 < sqrt (H*R^4+(magnetic α n)^2)+magnetic α n:=add_pos_of_nonneg_of_pos (sqrt_nonneg _) B
  have E:(sqrt (H*R^4+(magnetic α n)^2)-magnetic α n)*
      (sqrt (H*R^4+(magnetic α n)^2)+magnetic α n)=H*R^4:=by nlinarith only [S]
  unfold probeEnergy inducedWZ
  rw [actual_DBI P,actual_flux]
  have W:(H⁻¹*(2*Real.pi*α)*(2*Real.pi*n))=4*Real.pi*H⁻¹*magnetic α n:=by unfold magnetic;ring
  rw [W,←mul_sub,show sqrt (H*R^4+(magnetic α n)^2)-magnetic α n=
    H*R^4/(sqrt (H*R^4+(magnetic α n)^2)+magnetic α n) from (eq_div_iff T.ne').2 E]
  field_simp [P.ne',T.ne']
  <;>ring
theorem large_flux{H α:ℝ}(P:0<H)(A:0<α)(R g:ℝ):
    Tendsto (fun n:ℝ↦n*probeEnergy H R α n g) atTop
      (𝓝 (2*charge5 α*R^4/(g*α))):=by
  have S:0<Real.pi*α:=by positivity
  have Q:=((tendsto_inv_atTop_zero (𝕜:=ℝ)).pow 2).const_mul (H*R^4)
  rw [zero_pow (by norm_num:2≠(0:ℕ)),mul_zero] at Q
  have L:=continuous_sqrt.continuousAt.tendsto.comp (Q.add_const ((Real.pi*α)^2))
  simp only [zero_add,sq_sqrt (by positivity)] at L
  rw [sqrt_sq S.le] at L
  have E:2*(Real.pi*α)≠0:=by positivity
  -- Fix the numerator explicitly before applying the true finite-n equality.
  have U:Tendsto (fun n:ℝ↦(4*Real.pi*charge5 α/g*R^4)/
      (sqrt (H*R^4*n⁻¹^2+(Real.pi*α)^2)+Real.pi*α)) atTop
      (𝓝 ((4*Real.pi*charge5 α/g*R^4)/(Real.pi*α+Real.pi*α))):=
    tendsto_const_nhds.div (L.add_const (Real.pi*α)) (by simpa only [two_mul] using E)
  have C:(4*Real.pi*charge5 α/g*R^4)/(Real.pi*α+Real.pi*α)=2*charge5 α*R^4/(g*α):=by
    by_cases G:g=0
    · simp [G]
    · field_simp [G,S.ne',A.ne',Real.pi_ne_zero];ring
  rw [C] at U
  apply U.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with n N
  rw [actual_cancelled P A N]
  have F:sqrt (H*R^4+(magnetic α n)^2)=n*sqrt (H*R^4*n⁻¹^2+(Real.pi*α)^2):=by
    calc _=sqrt (n^2*(H*R^4*n⁻¹^2+(Real.pi*α)^2)):=by
           congr 1;unfold magnetic
           field_simp [N.ne'] <;> ring
         _=_:=by rw [sqrt_mul (sq_nonneg n),sqrt_sq N.le]
  rw [F,magnetic,show Real.pi*α*n=n*(Real.pi*α) by ring,←mul_add]
  field_simp [N.ne',show sqrt (H*R^4*n⁻¹^2+(Real.pi*α)^2)+Real.pi*α≠0 by positivity]
  <;> ring

#print axioms true_metric
#print axioms actual_angular_det
#print axioms actual_D3_charge
#print axioms actual_cancelled
#print axioms large_flux
end AdS5CFT4.Localization.N1StarD5Flux
