import AdS5CFT4.Moduli.D3EllipsoidBallRadial
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue
/-! Genuine area-coordinate chart on the selected exterior with at
least one zero squared axis; the positive-radius chart then covers
every z>0. No extension through a source locus is used. -/
noncomputable section
namespace AdS5CFT4.Moduli.Ellipsoid
open Filter Set Finset Real
open scoped BigOperators Topology

theorem areaZ_anti {L:ℝ}{a:R6}(Lp:0<L)(an:∀i,0≤a i):
    StrictAntiOn (areaZ L a) (Ioi (0:ℝ)):=by
  apply strictAntiOn_of_deriv_neg (convex_Ioi _)
  · exact fun r rp=>(areaZ_jet (L:=L) an rp).continuousAt.continuousWithinAt
  · intro r rp
    rw [interior_Ioi] at rp
    exact areaZ_strict_jet Lp an rp

def polyAxis (a:R6)(s:ℝ):ℝ:=∏i:Fin 6,(s+a i)

theorem polyAxis_zero {a:R6}(az:∃i,a i=0):polyAxis a 0=0:=by
  obtain ⟨i,hi⟩:=az
  unfold polyAxis
  exact prod_eq_zero (mem_univ i) (by simp [hi])

theorem areaZ_surj {L z:ℝ}{a:R6}(Lp:0<L)(an:∀i,0≤a i)(az:∃i,a i=0)(zp:0<z):
    ∃r:ℝ,0<r ∧ areaZ L a r=z:=by
  let q0:ℝ:=L^4/z^2
  have qp:0<q0:=by dsimp [q0];positivity
  have c:Continuous (polyAxis a):=by unfold polyAxis;fun_prop
  have e:q0^6∈Icc (polyAxis a 0) (polyAxis a (q0+1)):=by
    constructor
    · rw [polyAxis_zero az];positivity
    · have P:(q0+1)^6≤polyAxis a (q0+1):=by
        unfold polyAxis
        have H:=Finset.prod_le_prod₀ (s:=(univ:Finset (Fin 6)))
          (f:=fun _=>q0+1) (g:=fun i=>q0+1+a i) (fun _ _=>by positivity)
          (fun i _=>by linarith [an i])
        simpa using H
      exact (pow_lt_pow_left₀ (lt_add_one q0) qp.le (by decide:6≠0)).le.trans P
  obtain ⟨s,hs,E⟩:=intermediate_value_Icc (show (0:ℝ)≤q0+1 by positivity) c.continuousOn e
  have sp:0<s:=lt_of_le_of_ne hs.1 (by
    intro h
    rw [←h,polyAxis_zero az] at E
    exact (pow_ne_zero _ qp.ne') E.symm)
  let r:=sqrt s
  have rp:0<r:=sqrt_pos.2 sp
  have qE:q a r^6=q0^6:=by
    rw [q_power an rp]
    simpa [r,axis,sq_sqrt sp.le,polyAxis] using E
  have Q:q a r=q0:=by
    rcases lt_trichotomy (q a r) q0 with h|h|h
    · linarith [pow_lt_pow_left₀ h (q_pos a r).le (by decide:6≠0)]
    · exact h
    · linarith [pow_lt_pow_left₀ h qp.le (by decide:6≠0)]
  refine ⟨r,rp,?_⟩
  have z2:areaZ L a r^2=z^2:=by
    rw [areaZ_sq,Q]
    dsimp [q0]
    field_simp [Lp.ne',zp.ne']
  have zp':=areaZ_pos Lp a r
  nlinarith [sq_nonneg (areaZ L a r-z)]

def areaRadius (L:ℝ)(a:R6)(z:ℝ):ℝ:=
  if h:0<L∧(∀i,0≤a i)∧(∃i,a i=0)∧0<z then
    Classical.choose (areaZ_surj h.1 h.2.1 h.2.2.1 h.2.2.2)
  else 0

theorem areaRadius_spec {L z:ℝ}{a:R6}(Lp:0<L)(an:∀i,0≤a i)(az:∃i,a i=0)(zp:0<z):
    0<areaRadius L a z ∧ areaZ L a (areaRadius L a z)=z:=by
  unfold areaRadius
  rw [dif_pos ⟨Lp,an,az,zp⟩]
  exact Classical.choose_spec (areaZ_surj Lp an az zp)

theorem areaRadius_cont {L z:ℝ}{a:R6}(Lp:0<L)(an:∀i,0≤a i)(az:∃i,a i=0)(zp:0<z):
    ContinuousAt (areaRadius L a) z:=by
  let r:=areaRadius L a z
  have R:=areaRadius_spec Lp an az zp
  have rp:0<r:=R.1
  have ant:=areaZ_anti Lp an
  apply tendsto_order.2
  constructor
  · intro b hb
    let u:ℝ:=(max b 0+r)/2
    have u0:0<u:=by dsimp [u];positivity
    have bu:b<u:=by dsimp [u];linarith [le_max_left b 0]
    have ur:u<r:=by
      dsimp [u]
      linarith [max_lt hb rp]
    have ez:z<areaZ L a u:=by rw [←R.2];exact ant u0 rp ur
    filter_upwards [eventually_lt_nhds ez,eventually_gt_nhds zp] with y hy yp
    have Y:=areaRadius_spec Lp an az yp
    refine bu.trans ?_
    by_contra! h
    have q:areaZ L a u≤areaZ L a (areaRadius L a y):=ant.antitoneOn Y.1 u0 h
    rw [Y.2] at q
    linarith
  · intro b hb
    let u:ℝ:=(r+b)/2
    have ru:r<u:=by dsimp [u];linarith
    have u0:0<u:=rp.trans ru
    have ub:u<b:=by dsimp [u];linarith
    have ez:areaZ L a u<z:=by rw [←R.2];exact ant rp u0 ru
    filter_upwards [eventually_gt_nhds ez,eventually_gt_nhds zp] with y hy yp
    have Y:=areaRadius_spec Lp an az yp
    refine lt_trans ?_ ub
    by_contra! h
    have q:areaZ L a (areaRadius L a y)≤areaZ L a u:=ant.antitoneOn u0 Y.1 h
    rw [Y.2] at q
    linarith

theorem areaRadius_jet {L z:ℝ}{a:R6}(Lp:0<L)(an:∀i,0≤a i)(az:∃i,a i=0)(zp:0<z):
    HasDerivAt (areaRadius L a) (deriv (areaZ L a) (areaRadius L a z))⁻¹ z:=by
  have p:=(areaRadius_spec Lp an az zp).1
  have J:=areaZ_jet (L:=L) an p
  have n:deriv (areaZ L a) (areaRadius L a z)≠0:=
    (areaZ_strict_jet Lp an p).ne
  have D:HasDerivAt (areaZ L a) (deriv (areaZ L a) (areaRadius L a z)) (areaRadius L a z):=J.congr_deriv J.deriv.symm
  apply D.of_local_left_inverse (areaRadius_cont Lp an az zp) n
  filter_upwards [eventually_gt_nhds zp] with y yp
  exact (areaRadius_spec Lp an az yp).2

#print axioms areaZ_surj
#print axioms areaRadius_cont
#print axioms areaRadius_jet
end AdS5CFT4.Moduli.Ellipsoid
