import AdS5CFT4.Moduli.LLMSuperstarField
import AdS5CFT4.Moduli.SphereSTUDualFlux
/-! The same uniform gray disk has fixed weighted fermion area
but a larger second moment. Independently the actual m=0 STU
mixed five-form angular flux gives the giant dipole count and
their total BPS angular momentum. L=1 radius units, with N
from the independent round S5 D3 magnetic flux. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.Superstar
open Real Set MeasureTheory Metric SphereSTUOne
open scoped Topology Interval

def area(q:ℝ):ℝ:=∫w in ball (0:ℂ) (rad q),fill q
def holeArea(q:ℝ):ℝ:=∫w in ball (0:ℂ) (rad q),1-fill q
def moment(q:ℝ):ℝ:=∫w in ball (0:ℂ) (rad q),fill q*‖w‖^2
def cftCharge(N q:ℝ):ℝ:=N^2*(moment q/Real.pi-1/2)

theorem actual_disk_area(R:ℝ)(P:0≤R):(∫_ in ball (0:ℂ) R,(1:ℝ))=Real.pi*R^2:=by
  rw [polar_disk (fun _=>1) continuous_const P]
  simp only [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_one]
  rw [intervalIntegral.integral_mul_const,integral_id]
  ring

theorem norm_polar_sq(s θ:ℝ):‖polarPoint s θ‖^2=s^2:=by
  rw [polarPoint,←Complex.polarCoord_symm_apply (s,θ)]
  rw [Complex.norm_polarCoord_symm,sq_abs]

theorem actual_disk_moment(R:ℝ)(P:0≤R):(∫w in ball (0:ℂ) R,‖w‖^2)=Real.pi*R^4/2:=by
  rw [polar_disk (fun z:ℂ=>‖z‖^2) (by fun_prop) P]
  simp_rw [norm_polar_sq,intervalIntegral.integral_const,sub_zero,smul_eq_mul]
  have E:(fun s:ℝ=>s*(2*Real.pi*s^2))=fun s=>2*Real.pi*s^3:=by funext s;ring
  rw [E,intervalIntegral.integral_const_mul,integral_pow]
  norm_num
  ring

theorem area_and_holes{q:ℝ}(Q:0≤q):area q=Real.pi ∧ holeArea q=Real.pi*q:=by
  have K:0<1+q:=by positivity
  have E:rad q^2=1+q:=sq_sqrt K.le
  unfold area holeArea
  rw [show (fun _ :ℂ=>fill q)=fun _=>(fill q)*1 by funext x;ring,
    show (fun _ :ℂ=>1-fill q)=fun _=>(1-fill q)*1 by funext x;ring,
    integral_const_mul,integral_const_mul,actual_disk_area (rad q) (sqrt_nonneg _),E]
  unfold fill
  constructor <;>field_simp [K.ne'] <;>ring

theorem charge_moment{q:ℝ}(Q:0≤q)(N:ℝ):
    moment q=Real.pi*(1+q)/2 ∧ cftCharge N q=N^2*q/2:=by
  have K:0<1+q:=by positivity
  have E:rad q^2=1+q:=sq_sqrt K.le
  have M:moment q=Real.pi*(1+q)/2:=by
    unfold moment fill
    rw [integral_const_mul,actual_disk_moment (rad q) (sqrt_nonneg _),show rad q^4=(rad q^2)^2 by ring,E]
    field_simp [K.ne'] <;>ring
  refine ⟨M,?_⟩
  unfold cftCharge
  rw [M]
  field_simp [pi_ne_zero] <;>ring

theorem superstar_a{q:ℝ}(Q:0≤q):aAt 1 q 0=q:=by
  simp [aAt,mAt,←pow_two,sqrt_sq Q]

theorem actual_mixed_five{q r:ℝ}(Q:0≤q)(P:0<r):
    SphereSTUDualProbe.gFiveAngular 1 q 0 r=q:=by
  rw [SphereSTUDualProbe.original_G5_angular Q P,superstar_a Q]
  ring

def latitudeDensity(N q θ:ℝ):ℝ:=N*q*(2*sin θ*cos θ)
def giantSpin(N θ:ℝ):ℝ:=N*sin θ^2
theorem actual_muSq_jet(θ:ℝ):HasDerivAt (fun t=>cos t^2) (-2*sin θ*cos θ) θ:=by
  apply (((hasDerivAt_id' θ).cos).fun_pow 2).congr_deriv
  norm_num
  ring

theorem flux_density{q r:ℝ}(Q:0≤q)(P:0<r)(N θ:ℝ):
    -N*SphereSTUDualProbe.gFiveAngular 1 q 0 r*deriv (fun t=>cos t^2) θ=
      latitudeDensity N q θ:=by
  rw [actual_mixed_five Q P,(actual_muSq_jet θ).deriv]
  unfold latitudeDensity
  ring

theorem actual_giant_count(N q:ℝ):
    ∫θ in 0..Real.pi/2,latitudeDensity N q θ=N*q:=by
  have A(t:ℝ):HasDerivAt (fun x=>N*q*sin x^2) (latitudeDensity N q t) t:=by
    apply ((((hasDerivAt_id' t).sin).fun_pow 2).const_mul (N*q)).congr_deriv
    unfold latitudeDensity
    norm_num <;> try ring
    all_goals try ring
  have C:Continuous (latitudeDensity N q):=by unfold latitudeDensity;fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _=>A x) (C.intervalIntegrable _ _)]
  simp [sin_pi_div_two]

theorem actual_giant_spin(N q:ℝ):
    ∫θ in 0..Real.pi/2,latitudeDensity N q θ*giantSpin N θ=N^2*q/2:=by
  have A(t:ℝ):HasDerivAt (fun x=>N^2*q/2*sin x^4) (latitudeDensity N q t*giantSpin N t) t:=by
    apply ((((hasDerivAt_id' t).sin).fun_pow 4).const_mul (N^2*q/2)).congr_deriv
    unfold latitudeDensity giantSpin
    norm_num <;> try ring
    all_goals try ring
  have C:Continuous (fun θ=>latitudeDensity N q θ*giantSpin N θ):=by unfold latitudeDensity giantSpin;fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _=>A x) (C.intervalIntegrable _ _)]
  simp [sin_pi_div_two]

theorem measured_bulk_spin{q N:ℝ}(Q:0≤q)(Np:0<N):
    chargeR (Real.pi/(2*N^2)) 1 0 q=cftCharge N q:=by
  rw [(charge_moment Q N).2]
  unfold chargeR charge
  rw [superstar_a Q]
  field_simp [Np.ne',pi_ne_zero] <;>ring

#print axioms actual_disk_moment
#print axioms charge_moment
#print axioms flux_density
#print axioms actual_giant_spin
#print axioms measured_bulk_spin
end AdS5CFT4.Moduli.LLM.Superstar
