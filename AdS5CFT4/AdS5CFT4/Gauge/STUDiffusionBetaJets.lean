import AdS5CFT4.Gauge.STUDiffusionThermo
/-! Actual first chemical-force jets along all affine entropy/charge
state variations. These are ordinary derivatives of the measured
physical β_i=μ_i/T chart. -/
noncomputable section
namespace AdS5CFT4.Gauge.STUDC
open AdS5CFT4.Moduli.STU Real Filter
open scoped BigOperators

def xPath(α:ℝ)(x y:Vec)(t:ℝ):Vec:=fun i=>cf (x i) (drift α x y i) t/sf α t
def weightedZ(x y:Vec):ℝ:=∑i:Fin 3,x i*y i*invWeight x i
def betaJet(x y:Vec)(i:Fin 3):ℝ:=
   2*π/tempFactor x*((1-x i^2)*y i*invWeight x i+
       x i*invWeight x i*2*weightedZ x y/tempFactor x)

theorem xPath_zero(α:ℝ)(x y:Vec):xPath α x y 0=x:=by funext i;simp [xPath,cf,sf]
theorem xPath_jet(α:ℝ)(x y:Vec)(i:Fin 3):
    HasDerivAt (fun t=>xPath α x y t i) ((1+x i^2)*y i) 0:=by
  have E:sf α 0≠0:=by norm_num [sf]
  apply ((cf_jet (x i) (drift α x y i) 0).div (sf_jet α 0) E).congr_deriv
  simp [cf,sf,drift] <;> ring
theorem invWeight_jet(α:ℝ)(x y:Vec)(i:Fin 3):
    HasDerivAt (fun t=>invWeight (xPath α x y t) i) (-2*x i*y i*invWeight x i) 0:=by
  have p:1+xPath α x y 0 i^2≠0:=by positivity
  apply ((hasDerivAt_const (0:ℝ) (1:ℝ)).div (((xPath_jet α x y i).pow 2).const_add 1) p).congr_deriv
  simp only [Pi.pow_apply,xPath_zero]
  unfold invWeight
  field_simp [show 1+x i^2≠0 by positivity]
  <;> ring
theorem tempFactor_jet(α:ℝ)(x y:Vec):
    HasDerivAt (fun t=>tempFactor (xPath α x y t)) (-2*weightedZ x y) 0:=by
  unfold tempFactor weightedZ
  apply ((HasDerivAt.fun_sum (u:=Finset.univ) (fun i _=>invWeight_jet α x y i)).sub_const 1).congr_deriv
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  all_goals (first | ring | simp)

theorem actual_beta_variation {x:Vec}(dp:0<tempFactor x)(α:ℝ)(y:Vec)(i:Fin 3):
    HasDerivAt (fun t=>beta (xPath α x y t) i) (betaJet x y i) 0:=by
  have H:tempFactor (xPath α x y 0)≠0:=by rw [xPath_zero];exact dp.ne'
  have J:=(((xPath_jet α x y i).fun_mul (invWeight_jet α x y i)).const_mul (2*π)).div
    (tempFactor_jet α x y) H
  have F:(fun t=>beta (xPath α x y t) i)=
      (fun t=>2*π*(xPath α x y t i*invWeight (xPath α x y t) i))/
        (fun t=>tempFactor (xPath α x y t)):=by
    funext t;change beta (xPath α x y t) i=_
    unfold beta
    change _=2*π*(xPath α x y t i*invWeight (xPath α x y t) i)/tempFactor (xPath α x y t)
    ring
  rw [F]
  apply J.congr_deriv
  rw [xPath_zero]
  unfold betaJet invWeight
  field_simp [dp.ne',show 1+x i^2≠0 by positivity]
  <;> ring

set_option maxHeartbeats 550000 in
theorem actual_energy_constrained_jet {s:ℝ}(sp:0<s)(α:ℝ)(x y:Vec):
    HasDerivAt (fun z=>energy0 (s*sf α z) (fun i=>s*cf (x i) (drift α x y i) z))
      (energy0 s (fun i=>s*x i)*((4*α+2*zsum x y)/3)) 0:=by
  have p:0<sf α 0:=by norm_num [sf]
  have ev:∀ᶠ z in nhds (0:ℝ),0<sf α z:=(sf_jet α 0).continuousAt.tendsto.eventually (eventually_gt_nhds p)
  have eq:(fun z=>energy0 (s*sf α z) (fun i=>s*cf (x i) (drift α x y i) z))=ᶠ[nhds (0:ℝ)]stateN s α x (drift α x y):=
    ev.mono (fun z zp=>physical_path_equality sp zp x (drift α x y))
  apply ((true_normal_jet p s x (drift α x y)).congr_of_eventuallyEq eq).congr_deriv
  rw [←physical_path_equality sp p x (drift α x y)]
  simp only [sf,cf,zero_mul,add_zero,mul_one]
  congr 1
  unfold stateD drift
  rw [logGd_zero,logGd_zero,logGd_zero]
  unfold sf zsum
  norm_num
  ring

theorem isochoric_energy_tangent {s:ℝ}(sp:0<s)(α:ℝ)(x y:Vec):
    deriv (fun z=>energy0 (s*sf α z) (fun i=>s*cf (x i) (drift α x y i) z)) 0=0 ↔
      α= -zsum x y/2:=by
  rw [(actual_energy_constrained_jet sp α x y).deriv]
  have h:energy0 s (fun i=>s*x i)≠0:=(exp_pos _).ne'
  rw [mul_eq_zero,or_iff_right h]
  constructor <;> intro E <;> linarith
#print axioms actual_beta_variation
#print axioms actual_energy_constrained_jet
#print axioms isochoric_energy_tangent
end AdS5CFT4.Gauge.STUDC
