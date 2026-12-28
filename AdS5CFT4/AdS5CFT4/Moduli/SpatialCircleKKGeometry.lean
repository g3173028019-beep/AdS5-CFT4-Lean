import AdS5CFT4.Moduli.SpatialCircleEuclidean
import AdS5CFT4.Gauge.AxionScreenRayleigh
/-! Neutral spatial AdS soliton, with a smooth compact circle.
Actual Lorentz metric is pulled back to u=H/r and dimensionless
boundary coordinates Xhat=(H/L²) X. Smooth proper period is π
in χhat, so integer KK momentum is 2n (not string winding).
The scalar zero-mode radial weights share the checked static
black-brane Rayleigh form, whereas nonzero circle momentum has
an additional positive inverse-f factor. -/
noncomputable section
namespace AdS5CFT4.Moduli.SpatialCircle.KK
open Real Matrix Filter Set
open scoped Matrix Topology
open AdS5CFT4.SUSY.SpatialSoliton (gDiag)
open AdS5CFT4.Gauge.AxionScreen (p w domain)

def f(u:ℝ):ℝ:=1-u^4
def chartJac(L H u:ℝ):Matrix (Fin 5) (Fin 5) ℝ:=
  Matrix.diagonal ![L^2/H,L^2/H,L^2/H,L^2/H,-H/u^2]
def originalMetric(L H r:ℝ):Matrix (Fin 5) (Fin 5) ℝ:=Matrix.diagonal (metricDiag L H r)
def pulledMetric(L H u:ℝ):Matrix (Fin 5) (Fin 5) ℝ:=
  (chartJac L H u)ᵀ*originalMetric L H (H/u)*chartJac L H u
def compactDiag(L u:ℝ)(i:Fin 5):ℝ:=![-L^2/u^2,L^2/u^2,L^2/u^2,L^2*f u/u^2,L^2/(u^2*f u)] i
def compactMetric(L u:ℝ):Matrix (Fin 5) (Fin 5) ℝ:=Matrix.diagonal (compactDiag L u)
def inverseMetric(L u:ℝ):Matrix (Fin 5) (Fin 5) ℝ:=Matrix.diagonal (fun i=>(compactDiag L u i)⁻¹)
def volumeDensity(L u:ℝ):ℝ:=sqrt (-(compactMetric L u).det)

theorem f_pos {u:ℝ}(hu:u∈domain):0<f u:=by
  unfold f;have H:=hu.2
  nlinarith [pow_lt_one₀ (show 0≤u from hu.1.le) H (by decide:4≠0)]
theorem compact_pullback {L H u:ℝ}(lp:0<L)(hp:0<H)(hu:u∈domain):
    pulledMetric L H u=compactMetric L u:=by
  have up:=hu.1
  have fp:=f_pos hu
  unfold pulledMetric chartJac originalMetric compactMetric
  rw [Matrix.diagonal_transpose,Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  fin_cases i <;>
    norm_num [metricDiag,gDiag,compactDiag,F,Black.lapse,f] <;>
    field_simp [lp.ne',hp.ne',up.ne',show 1-u^4≠0 from fp.ne'] <;>ring

theorem actual_volume {L u:ℝ}(lp:0<L)(hu:u∈domain):
    volumeDensity L u=L^5/u^5:=by
  have fp:=f_pos hu
  have up:=hu.1
  rw [volumeDensity,compactMetric,Matrix.det_diagonal]
  norm_num [compactDiag,Fin.prod_univ_succ]
  have E:-(-L^2/u^2*(L^2/u^2*(L^2/u^2*(L^2*f u/u^2*(L^2/(u^2*f u))))))=(L^5/u^5)^2:=by
    field_simp [up.ne',fp.ne'] <;>ring
  rw [E,sqrt_sq (by positivity)]

theorem inverse_exact {L u:ℝ}(lp:0<L)(hu:u∈domain):
    inverseMetric L u*compactMetric L u=1:=by
  rw [inverseMetric,compactMetric,Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases h:i=j
  · subst j
    have nz:compactDiag L u i≠0:=by
      fin_cases i <;>simp [compactDiag,lp.ne',hu.1.ne',(f_pos hu).ne']
    simp [Matrix.diagonal_apply_eq,Matrix.one_apply_eq,nz]
  · simp [Matrix.diagonal_apply_ne _ h,Matrix.one_apply_ne h]

def densInv(L u:ℝ)(i:Fin 5):ℝ:=volumeDensity L u*(inverseMetric L u) i i
theorem time_weight {L u:ℝ}(lp:0<L)(hu:u∈domain):densInv L u 0= -L^3*w u:=by
  rw [densInv,actual_volume lp hu,inverseMetric,Matrix.diagonal_apply_eq]
  norm_num [compactDiag,w];field_simp [lp.ne',hu.1.ne'] <;>ring
theorem circle_weight {L u:ℝ}(lp:0<L)(hu:u∈domain):densInv L u 3=L^3*w u/f u:=by
  rw [densInv,actual_volume lp hu,inverseMetric,Matrix.diagonal_apply_eq]
  norm_num [compactDiag,w];field_simp [lp.ne',hu.1.ne',(f_pos hu).ne'] <;>ring
theorem radial_weight {L u:ℝ}(lp:0<L)(hu:u∈domain):densInv L u 4=L^3*p u:=by
  rw [densInv,actual_volume lp hu,inverseMetric,Matrix.diagonal_apply_eq]
  norm_num [compactDiag,p];field_simp [lp.ne',hu.1.ne',(f_pos hu).ne'];unfold f;ring

theorem physical_circle_period {L H ℓ:ℝ}(lp:0<L)(hp:0<H)
    (smooth:Tendsto (fun s=>Black.circumference L H ℓ s/Black.properRadius L H s)
      (𝓝[>]0) (𝓝 (2*π))): H*ℓ/L^2=π:=by
  rw [(smooth_space_period lp hp).mp smooth]
  field_simp [lp.ne',hp.ne'] <;>ring

theorem integral_KK_period(n:ℤ)(χ:ℝ):cos (2*(n:ℝ)*(χ+π))=cos (2*(n:ℝ)*χ):=by
  rw [show 2*(n:ℝ)*(χ+π)=2*(n:ℝ)*χ+n*(2*π) by ring,cos_add_int_mul_two_pi]

#print axioms compact_pullback
#print axioms actual_volume
#print axioms time_weight
#print axioms circle_weight
#print axioms radial_weight
#print axioms physical_circle_period
#print axioms integral_KK_period
end AdS5CFT4.Moduli.SpatialCircle.KK
