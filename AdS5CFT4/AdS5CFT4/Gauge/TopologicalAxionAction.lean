import AdS5CFT4.Protected.TauBulkResponse
import AdS5CFT4.Protected.TauGaugeAction
import AdS5CFT4.Gauge.AxionScreenGeometry
/-! Independent thermal topological-source normalization.
The earlier IIB constant-background axiodilaton sigma-model variation
proves the real scalar kinetic Hessian and absence of a linear metric or
dilaton source (TauSigmaMetric); its S5 zero-mode angular normalization
and D3 reduction independently give Kχ. We put the true theta-source
χ=θ/(2π) into the actual Lorentzian EF metric, not a fitted QCD density.
The real-time correlator interpretation is the Son--Starinets
hep-th/0205051 prescription. -/
noncomputable section
namespace AdS5CFT4.Gauge.Topological
open Real AdS5CFT4.Gauge.HotShear AdS5CFT4.Gauge.AxionScreen
open AdS5CFT4.Moduli.Black AdS5CFT4.Moduli
open AdS5CFT4.Moduli.Black.Ix
open AdS5CFT4.Protected.Tau

def thetaKinetic(L G10 gs:ℝ):ℝ:=tauKinetic L G10 (1/gs) 0/(2*π)^2
theorem true_theta_kinetic {L G10 G5 gs:ℝ}(lp:0<L)(g10:0<G10)(g5:0<G5)(gp:0<gs)
    (red:EHZeroModeMatches L G10 G5):
    thetaKinetic L G10 gs=(gs/(2*π))^2/(16*π*G5):=by
  unfold thetaKinetic
  rw [reduced_kinetic lp g10 g5 (by positivity:0<1/gs) red]
  norm_num
  field_simp [Real.pi_ne_zero,g5.ne',gp.ne'] <;>ring

theorem theta_kinetic_positive {L G10 G5 gs:ℝ}(lp:0<L)(g10:0<G10)(g5:0<G5)(gp:0<gs)
    (red:EHZeroModeMatches L G10 G5):0<thetaKinetic L G10 gs:=by
  rw [true_theta_kinetic lp g10 g5 gp red];positivity

/-- Derivative of the literal Euclidean gauge term, with generators
tr(T_a T_b)=δ_ab/2. The physical real topological charge insertion is
tr(F Fdual)/(16π²), and Euclidean theta enters as -i times it. -/
theorem genuine_theta_source {d:ℕ}(g2 θ:ℝ)(f:Fin d→Fslot→ℂ):
    HasDerivAt (fun θ=>gaugeLagG g2 θ f) (-Complex.I*traceOdd f/(16*(π:ℂ)^2)) θ:=by
  unfold gaugeLagG
  have E:HasDerivAt (fun t:ℝ=>(t:ℂ)) (1:ℂ) θ:=by simpa using (hasDerivAt_id' θ).ofReal_comp
  convert (((E.const_mul (-Complex.I)).mul_const (traceOdd f)).div_const (16*(π:ℂ)^2)).const_add
    (traceEven f/(2*(g2:ℂ))) using 1
  · funext t;ring
  · ring

def grad(a b:ℝ):Ix→ℝ
  | v=>a
  | r=>b
  | x _=>0

def originalBilinear(L H r a b:ℝ):ℝ:=
  sqrt (-((metricBlock (bareJet L H r)).det))*
    sum5 (fun i=>sum5 (fun j=>inverse L r (lapse L H r) i j*grad a b i*grad a b j))

theorem original_bilinear {L H r:ℝ}(lp:0<L)(rp:0<r)(a b:ℝ):
    originalBilinear L H r a b=area L r*(2*a*b+lapse L H r*b^2):=by
  unfold originalBilinear
  rw [volume_det (bareJet L H r) lp rp]
  unfold bareJet
  norm_num [sum5,inverse,grad,Fin.sum_univ_three] <;>ring <;>simp

def thetaDensity(L H G10 gs r a b:ℝ):ℝ:=
  -tauKinetic L G10 (1/gs) 0/2*originalBilinear L H r (a/(2*π)) (b/(2*π))

theorem quadratic_theta_density {L H r:ℝ}(lp:0<L)(rp:0<r)(G10 gs a b:ℝ):
    thetaDensity L H G10 gs r a b=
      -thetaKinetic L G10 gs*area L r/2*(2*a*b+lapse L H r*b^2):=by
  unfold thetaDensity thetaKinetic
  rw [original_bilinear lp rp]
  ring

theorem actual_theta_momentum_r {L H r:ℝ}(lp:0<L)(rp:0<r)(G10 gs a b:ℝ):
    -deriv (fun b=>thetaDensity L H G10 gs r a b) b=
      thetaKinetic L G10 gs*area L r*(lapse L H r*b+a):=by
  simp_rw [quadratic_theta_density lp rp]
  have E:=(((hasDerivAt_id' b).const_mul (2*a)).fun_add
    ((hasDerivAt_pow 2 b).const_mul (lapse L H r))).const_mul
      (-thetaKinetic L G10 gs*area L r/2)
  rw [E.deriv]
  ring

theorem actual_theta_momentum_v {L H r:ℝ}(lp:0<L)(rp:0<r)(G10 gs a b:ℝ):
    -deriv (fun a=>thetaDensity L H G10 gs r a b) a=
      thetaKinetic L G10 gs*area L r*b:=by
  simp_rw [quadratic_theta_density lp rp]
  have E:=((((hasDerivAt_id' a).const_mul 2).mul_const b).add_const
      (lapse L H r*b^2)).const_mul (-thetaKinetic L G10 gs*area L r/2)
  rw [E.deriv];ring

#print axioms true_theta_kinetic
#print axioms genuine_theta_source
#print axioms actual_theta_momentum_r
#print axioms actual_theta_momentum_v
end AdS5CFT4.Gauge.Topological
