import AdS5CFT4.Moduli.RGDiskCartesianHarmonic
import AdS5CFT4.Moduli.D3WarpEinstein
/-! Full actual ten-dimensional Einstein equation of the continuum
D3 disk away from its plane. Reuse only the checked general 4+6
warped D3 tensor and self-dual F5 stress machinery, not the earlier
finite-center source/PDE. The Green Hessian is independently
derived in the continuous disk model. -/
noncomputable section
namespace AdS5CFT4.Moduli.RGWall.Disk.Harmonic
open Real Set Filter AdS5CFT4.Moduli
open scoped Topology BigOperators
def physH(L a:ℝ)(y:D3Transverse):ℝ:=L^4*Hcart (a^2) y
def Awarp(L a:ℝ)(y:D3Transverse):ℝ:=log (physH L a y)/4
def dA(a:ℝ)(y:D3Transverse)(i:Fin 6):ℝ:=Hgrad (a^2) y i/(4*Hcart (a^2) y)
def ddA(a:ℝ)(y:D3Transverse)(i j:Fin 6):ℝ:=
    Hhess (a^2) y i j/(4*Hcart (a^2) y)-Hgrad (a^2) y i*Hgrad (a^2) y j/(4*Hcart (a^2) y^2)
theorem H_pos {A S T:ℝ}(Ap:0<A)(Tp:0<T):0<H A S T:=by
  have dp:=delta_pos Ap (S:=S) Tp
  have sq:|N A S T|^2<delta A S T^2:=by rw [sq_abs,square_delta Ap Tp];exact lt_add_of_pos_right _ (by positivity)
  have d:|N A S T|<delta A S T:=(sq_lt_sq₀ (abs_nonneg _) dp.le).mp sq
  have e:=neg_abs_le (N A S T)
  have nn:0<delta A S T+N A S T:=by linarith
  unfold H
  have p:0<1+N A S T/delta A S T:=by
    rw [←(div_self dp.ne'),←add_div];positivity
  positivity
theorem Hcart_pos {a:ℝ}{y:D3Transverse}(ap:0<a)(Tp:0<T4 y):0<Hcart (a^2) y:=
  H_pos (sq_pos_of_pos ap) Tp
theorem physH_pos {L a:ℝ}{y:D3Transverse}(lp:0<L)(ap:0<a)(Tp:0<T4 y):0<physH L a y:=by
  unfold physH;positivity [Hcart_pos ap Tp]
theorem log_jet {L a:ℝ}{y:D3Transverse}(lp:0<L)(ap:0<a)(Tp:0<T4 y)(i:Fin 6):
    HasDerivAt (fun s=>Awarp L a (line y i s)) (dA a y i) 0:=by
  have h:HasDerivAt (fun s=>physH L a (line y i s)) (L^4*Hgrad (a^2) y i) 0:=(H_jet (sq_pos_of_pos ap) Tp i).const_mul _
  have nz:physH L a (line y i 0)≠0:=by simpa [line] using (physH_pos lp ap Tp).ne'
  apply ((h.log nz).div_const 4).congr_deriv
  unfold dA;simp [line,physH];field_simp [lp.ne',(Hcart_pos ap Tp).ne'] <;>ring
theorem log_hessian {a:ℝ}{y:D3Transverse}(ap:0<a)(Tp:0<T4 y)(i j:Fin 6):
    HasDerivAt (fun s=>dA a (line y j s) i) (ddA a y i j) 0:=by
  have h:HasDerivAt (fun s=>Hcart (a^2) (line y j s)) (Hgrad (a^2) y j) 0:=H_jet (sq_pos_of_pos ap) Tp j
  have nz:4*Hcart (a^2) (line y j 0)≠0:=by
    simpa [line] using mul_ne_zero (by norm_num: (4:ℝ)≠0) (Hcart_pos ap Tp).ne'
  apply ((gradient_jet (sq_pos_of_pos ap) Tp i j).div (h.const_mul 4) nz).congr_deriv
  unfold ddA;simp [line];field_simp [(Hcart_pos ap Tp).ne'] <;>ring
theorem log_symm(a:ℝ)(y:D3Transverse)(i j:Fin 6):ddA a y i j=ddA a y j i:=by
  unfold ddA;rw [actual_hess_symm (a^2) y i j];ring
theorem log_trace {a:ℝ}{y:D3Transverse}(ap:0<a)(Tp:0<T4 y):
    Warp.trD (ddA a y)= -4*Warp.norm2 (dA a y):=by
  unfold Warp.trD ddA
  rw [Finset.sum_sub_distrib,←Finset.sum_div,actual_hess_trace (sq_pos_of_pos ap) Tp]
  unfold Warp.norm2 dA;simp only [zero_div,zero_sub,Finset.mul_sum,←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl;intro i _
  field_simp [(Hcart_pos ap Tp).ne'] <;>ring
theorem true_disk_Einstein {L a:ℝ}{y:D3Transverse}(lp:0<L)(ap:0<a)(Tp:0<T4 y)(i j:Warp.Ix):
    Warp.cartRicci (Awarp L a) y i j=Multi.curvedStress (Awarp L a y) (dA a y) i j:=by
  have c:Continuous T4:=by unfold T4;fun_prop
  have near:∀ᶠ z in 𝓝 y,0<T4 z:=c.continuousAt.tendsto.eventually (eventually_gt_nhds Tp)
  rw [Multi.mapped_stress,←log_trace ap Tp]
  apply Warp.actual_Ricci
  · exact near.mono (fun z hz r=>log_jet lp ap hz r)
  · exact log_hessian ap Tp
  · exact log_symm a y
theorem true_electric_potential {L a:ℝ}{y:D3Transverse}(lp:0<L)(ap:0<a)(Tp:0<T4 y)(i:Fin 6):
    exp (3*Awarp L a y)*cartesianPartial (fun z=> -(physH L a z)⁻¹) i y=
      Multi.frameComponent (Awarp L a y) (dA a y) i:=by
  have d:HasDerivAt (fun s=>physH L a (line y i s)) (L^4*Hgrad (a^2) y i) 0:=(H_jet (sq_pos_of_pos ap) Tp i).const_mul _
  have nz:physH L a (line y i 0)≠0:=by simpa [line] using (physH_pos lp ap Tp).ne'
  have dd:=(d.inv nz).neg.deriv
  change deriv (fun s=> -(physH L a (line y i s))⁻¹) 0=_ at dd
  have e:exp (3*Awarp L a y)=exp (4*Awarp L a y)*exp (-Awarp L a y):=by rw [←exp_add];congr 1;ring
  have f:exp (4*Awarp L a y)=physH L a y:=by unfold Awarp;rw [show 4*(log (physH L a y)/4)=log (physH L a y) by ring,exp_log (physH_pos lp ap Tp)]
  unfold cartesianPartial
  change exp (3*Awarp L a y)*deriv (fun s=> -(physH L a (line y i s))⁻¹) 0=_
  rw [dd,e,f]
  simp [Pi.neg_apply,line,Multi.frameComponent,dA,physH]
  field_simp [lp.ne',(Hcart_pos ap Tp).ne'] <;>ring
#print axioms log_trace
#print axioms true_disk_Einstein
#print axioms true_electric_potential
end AdS5CFT4.Moduli.RGWall.Disk.Harmonic
