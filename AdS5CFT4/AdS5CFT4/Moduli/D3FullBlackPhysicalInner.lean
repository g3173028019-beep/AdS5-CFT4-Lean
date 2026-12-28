import AdS5CFT4.Moduli.D3FullBlackProper
/-! Apply the actual ten-dimensional internal Einstein row
to the genuine proper nonextremal full D3 chart. This is a
pointwise equivalence on the entire open exterior for every
positive L,K,h, without assuming the charge relation or
replacing the original 10d derivative by an unrelated radial jet. -/
noncomputable section
namespace AdS5CFT4.Moduli.FullBlackD3
open VolumeWarp VolumeWarp.BlackDiag Localized Ix Real
def chartU(L K y:ℝ):ℝ:=U L (K^4) (radial L K y)
def chartA(L K y:ℝ):ℝ:=A L (K^4) (radial L K y)
def chartf(L K h y:ℝ):ℝ:=blackf (h^4) (radial L K y)
def uRate(L C r:ℝ):ℝ:=r^3/(r^4+C)/slope L C r
def chartUp(L K y:ℝ):ℝ:=uRate L (K^4) (radial L K y)
theorem uRate_eq {L C r:ℝ}(lp:0<L)(Cp:0<C)(rp:0<r):
    uRate L C r=properD L C (U L C) r:=by unfold uRate properD;rw [(U_jet lp Cp rp).deriv]
theorem uRate_smooth {L C r:ℝ}(lp:0<L)(Cp:0<C)(rp:0<r):DifferentiableAt ℝ (uRate L C) r:=by
  have ds:DifferentiableAt ℝ (slope L C) r:=by
    unfold slope
    apply ((differentiableAt_const (c:=L)).div differentiableAt_id rp.ne').mul
    exact (((((U_jet lp Cp rp).const_mul 8).div_const 3).exp).differentiableAt)
  unfold uRate
  exact (((differentiableAt_pow 3).div ((differentiableAt_pow 4).add_const C)
    (show r^4+C≠0 by positivity)).div ds (slope_positive lp rp).ne')
theorem chartU_jet {L K:ℝ}(lp:0<L)(kp:0<K)(y:ℝ):
    HasDerivAt (chartU L K) (chartUp L K y) y:=by
  apply ((U_jet lp (pow_pos kp 4) (radial_pos (L:=L) kp y)).comp y (actual_proper_jet lp kp y)).congr_deriv
  unfold chartUp uRate
  ring
theorem chartA_jet {L K:ℝ}(lp:0<L)(kp:0<K)(y:ℝ):
    HasDerivAt (chartA L K) (deriv (chartA L K) y) y:=by
  have x:=radial_pos (L:=L) kp y
  have h₁:=actual_proper_jet lp kp y
  have h₂:=(((h₁.div_const L).log (show radial L K y/L≠0 by positivity)).add
    (((chartU_jet lp kp y).const_mul 2).div_const 3))
  exact h₂.differentiableAt.hasDerivAt
theorem chartf_jet {L K:ℝ}(lp:0<L)(kp:0<K)(h y:ℝ):
    HasDerivAt (chartf L K h) (deriv (chartf L K h) y) y:=by
  have x:=radial_pos (L:=L) kp y
  have q: HasDerivAt (fun z=>1-h^4/(radial L K z)^4) _ y:=
    ((hasDerivAt_const y (h^4)).div ((actual_proper_jet lp kp y).pow 4) (pow_ne_zero 4 x.ne')).const_sub 1
  exact q.differentiableAt.hasDerivAt
theorem chartUp_smooth {L K:ℝ}(lp:0<L)(kp:0<K)(y:ℝ):
    HasDerivAt (chartUp L K) (deriv (chartUp L K) y) y:=by
  exact ((uRate_smooth lp (pow_pos kp 4) (radial_pos (L:=L) kp y)).comp y
    (actual_proper_jet lp kp y).differentiableAt).hasDerivAt
theorem actual_chart_current_eq {L K:ℝ}(lp:0<L)(kp:0<K)(h:ℝ):
    Jvolume (chartA L K) (chartf L K h) (chartUp L K)=
      (fun y=>volumeJ L (K^4) (h^4) (radial L K y)):=by
  ext y
  unfold Jvolume chartA chartf chartUp volumeJ
  rw [uRate_eq lp (pow_pos kp 4) (radial_pos (L:=L) kp y)]
theorem actual_chart_current_jet {L K:ℝ}(lp:0<L)(kp:0<K)(h y:ℝ):
    HasDerivAt (Jvolume (chartA L K) (chartf L K h) (chartUp L K))
      (properD L (K^4) (volumeJ L (K^4) (h^4)) (radial L K y)) y:=by
  rw [actual_chart_current_eq lp kp h]
  have J:=current_jet (B:=h^4) lp (pow_pos kp 4) (radial_pos (L:=L) kp y)
  apply (J.comp y (actual_proper_jet lp kp y)).congr_deriv
  unfold properD
  rw [J.deriv]
  ring
theorem actual_original_internal_charge {L K h y:ℝ}(lp:0<L)(kp:0<K)(hp:0<h)
    (hy:chartHorizon L K h<y)(i:Fin 5):
    internalMixedRicci (staticWarp L (chartA L K) (chartU L K) (chartf L K h))
      (innerWarp L (chartU L K)) y i=
      frameSource L (chartU L K y) (s i)↔L^8=K^4*(K^4+h^4):=by
  rw [actual_static_breathing_iff (f:=chartf L K h) lp hy
    (fun _ hz=>actual_chart_blackf_positive lp kp hp hz)
    (fun z _=>chartA_jet lp kp z) (fun z _=>chartU_jet lp kp z)
    (fun z _=>chartf_jet lp kp h z) (chartUp_smooth lp kp y) i]
  have J:=actual_chart_current_jet lp kp h y
  have Eq:=internal_equation_charge (B:=h^4) lp (pow_pos kp 4) (radial_pos (L:=L) kp y)
  constructor
  · intro H
    exact Eq.mp (J.unique H)
  · intro H
    exact J.congr_deriv (Eq.mpr H)
#print axioms actual_chart_current_jet
#print axioms actual_original_internal_charge
end AdS5CFT4.Moduli.FullBlackD3
