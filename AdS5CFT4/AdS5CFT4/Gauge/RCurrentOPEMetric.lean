import AdS5CFT4.Gauge.RCurrentOPEBessel
import AdS5CFT4.Protected.BoundaryPhotonMetric
/-! Actual Euclidean black-D3 Maxwell quadratic profile. Order
(z,x₁,x₂,x₃,τ), unit source A₂=Φ(qz)e^{iqx₁}. Use the original
curl and paired-real-mode norm previously verified for vacuum,
but recompute black metric, inverse contraction, determinant.
ε=1/z_h⁴=(πT)⁴. Keep the deformation on fixed exterior cutoffs. -/
noncomputable section
namespace AdS5CFT4.Gauge.RCurrentOPE
open Real Complex Matrix Finset
open AdS5CFT4.Protected.BoundaryPhoton
open scoped BigOperators

def black(e z:ℝ):ℝ:=1-e*z^4
def blackMetric(L e z:ℝ):Matrix Ix Ix ℝ:=Matrix.diagonal fun i=>
  (L/z)^2*(if i=0 then (black e z)⁻¹ else if i=4 then black e z else 1)
def blackInv(L e z:ℝ):Matrix Ix Ix ℝ:=Matrix.diagonal fun i=>
  (z/L)^2*(if i=0 then black e z else if i=4 then (black e z)⁻¹ else 1)
def blackVolume(L e z:ℝ):ℝ:=sqrt ((blackMetric L e z).det)

theorem black_det (L e z:ℝ)(hb:0<black e z):(blackMetric L e z).det=(L/z)^10:=by
  rw [blackMetric,Matrix.det_diagonal]
  norm_num [Fin.prod_univ_succ]
  field_simp [hb.ne'] <;>ring

theorem black_volume {L e z:ℝ}(hl:0<L)(hz:0<z)(hb:0<black e z):
    blackVolume L e z=(L/z)^5:=by
  rw [blackVolume,black_det _ _ _ hb,show (L/z)^10=((L/z)^5)^2 by ring,sqrt_sq (by positivity)]

theorem true_black_inverse {L e z:ℝ}(hl:0<L)(hz:0<z)(hb:0<black e z):
    blackMetric L e z*blackInv L e z=1:=by
  rw [blackMetric,blackInv,Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases H:i=j
  · subst j
    fin_cases i <;>norm_num [Matrix.one_apply] <;>field_simp [hl.ne',hz.ne',hb.ne'] <;>ring
  · simp [H,Matrix.one_apply]

def kineticDensity(L g e q:ℝ)(p:Y):ℝ:=
  blackVolume L e (p 0)/(4*g^2)*∑m:Ix,∑n:Ix,
    blackInv L e (p 0) m m*blackInv L e (p 0) n n*‖field q p m n‖^2

theorem actual_black_curl_norm (L e q:ℝ)(hq:0<q)(p:Y)(hz:0<p 0):
    (∑m:Ix,∑n:Ix,blackInv L e (p 0) m m*blackInv L e (p 0) n n*‖field q p m n‖^2)
    =2*(p 0/L)^4*(black e (p 0)*(slope q (p 0))^2+q^2*(profile q (p 0))^2):=by
  simp_rw [actual_curl q hq p hz]
  norm_num [blackInv,Matrix.diagonal_apply_eq,Fin.sum_univ_succ,partialProfile]
  have H:=partial0_norm q p
  have K:=partial1_norm q p
  norm_num [partialProfile] at H K
  rw [H,K]
  ring

theorem actual_black_density {L g e q:ℝ}(hl:0<L)(hg:0<g)(hq:0<q)(p:Y)(hz:0<p 0)
    (hb:0<black e (p 0)):
    kineticDensity L g e q p=L/(2*g^2)*(black e (p 0)*(slope q (p 0))^2+q^2*(profile q (p 0))^2)/(p 0):=by
  unfold kineticDensity
  rw [black_volume hl hz hb,actual_black_curl_norm L e q hq p hz]
  field_simp [hl.ne',hg.ne',hz.ne'] <;>ring

/-- Exact difference of the genuine local action density at the
fixed normalized vacuum profile. Not a changing-source/dynamical
family; the genuine first on-shell variation additionally requires
the stationarity/boundary condition stated in the integrated bridge. -/
theorem true_metric_variation {L g e q:ℝ}(hl:0<L)(hg:0<g)(hq:0<q)(p:Y)(hz:0<p 0)
    (hb:0<black e (p 0)):
    kineticDensity L g e q p-kineticDensity L g 0 q p=
      -e*L/(2*g^2)*(p 0)^3*(slope q (p 0))^2:=by
  rw [actual_black_density hl hg hq p hz hb,actual_black_density hl hg hq p hz (by simp [black])]
  unfold black
  field_simp [hg.ne',hz.ne'] <;>ring

#print axioms true_black_inverse
#print axioms actual_black_curl_norm
#print axioms true_metric_variation
end AdS5CFT4.Gauge.RCurrentOPE
