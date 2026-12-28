import AdS5CFT4.Gauge.RindlerEnergySlice
/-! Actual conserved Killing charge over a finite spacetime rectangle,
with all five coordinate faces. No-flux on spatial faces suffices to
equate distinct time caps; no assumption of a static scalar solution. -/
noncomputable section
namespace AdS5CFT4.Gauge.Rindler.Energy
open Set MeasureTheory AdS5CFT4.Gauge.Rindler

theorem mu_diff (M2:ℝ)(q:World):DifferentiableAt ℝ (mu M2) q:=by
  unfold mu volumeDensity;fun_prop

theorem energy_diff {L M2:ℝ}{q:World}(lp:0<L)(rp:L<q 1)(F:World→ℝ)(H:SmoothAt F q):
    DifferentiableAt ℝ (energyAt L M2 F) q:=by
  have X: DifferentiableAt ℝ (fun q=>A L q*(p F q 0)^2) q:=
    (A_diff lp rp).mul ((H.gradientDiff 0).pow 2)
  have Y(i:Spatial):DifferentiableAt ℝ (fun q=>B L q i*(p F q i.succ)^2) q:=
    (B_diff lp rp i).mul ((H.gradientDiff i.succ).pow 2)
  have S:DifferentiableAt ℝ (fun q=>∑i:Spatial,B L q i*(p F q i.succ)^2) q:=
    DifferentiableAt.fun_sum (u:=Finset.univ) (fun i _=>Y i)
  have Z:DifferentiableAt ℝ (fun q=>mu M2 q*(F q)^2) q:=(mu_diff M2 q).mul (H.diff.pow 2)
  have D:=((X.fun_add S).fun_add Z).const_mul (1/2:ℝ)
  convert D using 1
  funext q
  unfold energyAt energy
  ring

theorem energyFlux_diff {L:ℝ}{q:World}(lp:0<L)(rp:L<q 1)(F:World→ℝ)(H:SmoothAt F q)(i:Spatial):
    DifferentiableAt ℝ (energyFlux L F i) q:=
  ((spatial_momentum_differentiable lp rp F H i).neg).mul (H.gradientDiff 0)

def conservedCurrent(L M2:ℝ)(F:World→ℝ)(i:Idx):World→ℝ:=
  Fin.cases (energyAt L M2 F) (energyFlux L F) i

theorem actual_current_diff {L M2:ℝ}{q:World}(lp:0<L)(rp:L<q 1)(F:World→ℝ)(H:SmoothAt F q)(i:Idx):
    DifferentiableAt ℝ (conservedCurrent L M2 F i) q:=by
  cases i using Fin.cases with
  | zero=>exact energy_diff lp rp F H
  | succ i=>exact energyFlux_diff lp rp F H i

theorem actual_current_divergence {L M2:ℝ}{q:World}(lp:0<L)(rp:L<q 1)(F:World→ℝ)(H:SmoothAt F q):
    (∑i:Idx,p (conservedCurrent L M2 F i) q i)= -p F q 0*rawWave L M2 F q:=by
  rw [Fin.sum_univ_succ]
  simp only [conservedCurrent,Fin.cases_zero,Fin.cases_succ]
  have E:p (energyAt L M2 F) q 0=deriv (fun u=>energyAt L M2 F (shift q 0 u)) 0:=
    (actual_partial (energy_diff lp rp F H) 0).deriv.symm
  have J(i:Spatial):p (energyFlux L F i) q i.succ=
      deriv (fun u=>energyFlux L F i (shift q i.succ u)) 0:=
    (actual_partial (energyFlux_diff lp rp F H i) i.succ).deriv.symm
  rw [E]
  simp_rw [J]
  exact actual_energy_conservation lp rp F H

def capsFlux(L M2:ℝ)(F:World→ℝ)(l u:World):ℝ:=
  ∑i:Idx,((∫x:Slice in Icc (i.removeNth l) (i.removeNth u),conservedCurrent L M2 F i (i.insertNth (u i) x))-
    ∫x:Slice in Icc (i.removeNth l) (i.removeNth u),conservedCurrent L M2 F i (i.insertNth (l i) x))

theorem actual_spacetime_stokes {L M2:ℝ}{l u:World}(lp:0<L)(rp:L<l 1)(box:l≤u)(F:World→ℝ)
    (H:∀q∈Icc l u,SmoothAt F q)(P:∀q∈Icc l u,rawWave L M2 F q=0):
    capsFlux L M2 F l u=0:=by
  let J:=conservedCurrent L M2 F
  let D:=fun (i:Idx)(q:World)=>fderiv ℝ (J i) q
  have dif (q:World)(hq:q∈Icc l u)(i:Idx):DifferentiableAt ℝ (J i) q:=
    actual_current_diff lp (rp.trans_le (hq.1 1)) F (H q hq) i
  have loc (q:World)(hq:q∈Icc l u):(∑i:Idx,D i q (basis i))=0:=by
    change (∑i:Idx,p (conservedCurrent L M2 F i) q i)=0
    rw [actual_current_divergence lp (rp.trans_le (hq.1 1)) F (H q hq),P q hq,mul_zero]
  have cont(i:Idx):ContinuousOn (J i) (Icc l u):=fun q hq=>(dif q hq i).continuousAt.continuousWithinAt
  have Z:IntegrableOn (fun _:World=>(0:ℝ)) (Icc l u):=integrableOn_zero
  have I:IntegrableOn (fun q=>∑i:Idx,D i q (basis i)) (Icc l u):=
    Z.congr_fun (fun q hq=>(loc q hq).symm) measurableSet_Icc
  have B:=integral_divergence_of_hasFDerivAt_off_countable' (n:=4) l u box J D ∅ countable_empty cont
    (fun q hq i=>(dif q ⟨fun j=>(hq.1 j trivial).1.le,fun j=>(hq.1 j trivial).2.le⟩ i).hasFDerivAt) I
  change (∫q in Icc l u,∑i:Idx,D i q (basis i))=capsFlux L M2 F l u at B
  rw [setIntegral_congr_fun measurableSet_Icc loc] at B
  simp only [integral_zero] at B
  exact B.symm

def zeroSpatial(L:ℝ)(F:World→ℝ)(l u:World):Prop:=
  ∀i:Spatial,∀x∈Icc (i.succ.removeNth l) (i.succ.removeNth u),
    energyFlux L F i (i.succ.insertNth (l i.succ) x)=0 ∧
    energyFlux L F i (i.succ.insertNth (u i.succ) x)=0

theorem spatial_faces_zero {L M2:ℝ}{l u:World}{F:World→ℝ}(Z:zeroSpatial L F l u):
    (∑i:Spatial,((∫x:Slice in Icc (i.succ.removeNth l) (i.succ.removeNth u),
      conservedCurrent L M2 F i.succ (i.succ.insertNth (u i.succ) x))-
      ∫x:Slice in Icc (i.succ.removeNth l) (i.succ.removeNth u),
      conservedCurrent L M2 F i.succ (i.succ.insertNth (l i.succ) x)))=0:=by
  apply Finset.sum_eq_zero
  intro i _
  have A:(∫x:Slice in Icc (i.succ.removeNth l) (i.succ.removeNth u),
      conservedCurrent L M2 F i.succ (i.succ.insertNth (u i.succ) x))=0:=by
    rw [show (∫x:Slice in Icc (i.succ.removeNth l) (i.succ.removeNth u),
      conservedCurrent L M2 F i.succ (i.succ.insertNth (u i.succ) x))=
      ∫x:Slice in Icc (i.succ.removeNth l) (i.succ.removeNth u),(0:ℝ) from
      setIntegral_congr_fun measurableSet_Icc (fun x hx=>(Z i x hx).2)]
    simp
  have B:(∫x:Slice in Icc (i.succ.removeNth l) (i.succ.removeNth u),
      conservedCurrent L M2 F i.succ (i.succ.insertNth (l i.succ) x))=0:=by
    rw [show (∫x:Slice in Icc (i.succ.removeNth l) (i.succ.removeNth u),
      conservedCurrent L M2 F i.succ (i.succ.insertNth (l i.succ) x))=
      ∫x:Slice in Icc (i.succ.removeNth l) (i.succ.removeNth u),(0:ℝ) from
      setIntegral_congr_fun measurableSet_Icc (fun x hx=>(Z i x hx).1)]
    simp
  rw [A,B,sub_self]

theorem energy_conserved {L M2 t0 t1:ℝ}{a b:Slice}(lp:0<L)(rp:L<a 0)(box:a≤b)(time:t0≤t1)(F:World→ℝ)
    (H:∀q∈Icc (event t0 a) (event t1 b),SmoothAt F q)
    (P:∀q∈Icc (event t0 a) (event t1 b),rawWave L M2 F q=0)
    (Z:zeroSpatial L F (event t0 a) (event t1 b)):
    energyCharge L M2 t1 F a b=energyCharge L M2 t0 F a b:=by
  have box5:event t0 a≤event t1 b:=by
    intro j
    cases j using Fin.cases with
    | zero=>exact time
    | succ i=>exact box i
  have D:=actual_spacetime_stokes lp rp box5 F H P
  rw [capsFlux,Fin.sum_univ_succ,spatial_faces_zero Z,add_zero] at D
  simp only [event,Fin.removeNth_zero,Fin.tail_cons,Fin.cons_zero,Fin.insertNth_zero',conservedCurrent,Fin.cases_zero] at D
  exact sub_eq_zero.mp D

#print axioms actual_spacetime_stokes
#print axioms energy_conserved
end AdS5CFT4.Gauge.Rindler.Energy
