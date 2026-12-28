import AdS5CFT4.Moduli.D3WarpTensor
/-! True coordinate Riemann tensor of the already verified warped
ten-dimensional Cartesian connection. At a stationary warp point
the connection vanishes but its genuine second-derivative part
does not. Conventions contract first and third indices to cartRicci. -/
noncomputable section
namespace AdS5CFT4.Moduli.Warp
open Ix Filter Real
open scoped Topology BigOperators

def cartRiemann(A:D3Transverse→ℝ)(y:D3Transverse)(k i r s:Ix):ℝ:=
  coordD r (fun z=>connection A z k i s) y-
  coordD s (fun z=>connection A z k i r) y+
  tot (fun l=>connection A y k l r*connection A y l i s)-
  tot (fun l=>connection A y k l s*connection A y l i r)

theorem actual_connection_jet {A:D3Transverse→ℝ} {u:D3Transverse→Der}
    {y:D3Transverse} {D:Hess}
    (nA:∀ᶠ w in 𝓝 y,∀r,HasDerivAt (fun s:ℝ=>A (w+s•transverseAxis r)) (u w r) 0)
    (du:∀a r,HasDerivAt (fun s:ℝ=>u (y+s•transverseAxis r) a) (D a r) 0)
    (r k i j:Ix):
    coordD r (fun z=>connection A z k i j) y=dΓ (exp (-4*A y)) (u y) D r k i j:=by
  have da:=Filter.Eventually.self_of_nhds nA
  rw [←derivative_symbols da du]
  cases r with
  | p _=>rfl
  | t a=>
    have c:ContinuousAt (fun s:ℝ=>y+s•transverseAxis a) 0:=by fun_prop
    have ci:Tendsto (fun s:ℝ=>y+s•transverseAxis a) (𝓝 0) (𝓝 y):=by
      simpa only [zero_smul,add_zero] using c.tendsto
    have n:=ci.eventually nA
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [n] with t ht
    exact connection_components ht k i j

theorem Gamma_zero(h:ℝ)(k i j:Ix):Γ h (0:Der) k i j=0:=by
  cases k <;>cases i <;>cases j <;>simp [Γ]

theorem critical_mixed_riemann {A:D3Transverse→ℝ} {u:D3Transverse→Der}
    {y:D3Transverse} {D:Hess}
    (nA:∀ᶠ w in 𝓝 y,∀r,HasDerivAt (fun s:ℝ=>A (w+s•transverseAxis r)) (u w r) 0)
    (du:∀a r,HasDerivAt (fun s:ℝ=>u (y+s•transverseAxis r) a) (D a r) 0)
    (u0:u y=0)(a b:Fin 6):
    cartRiemann A y (.t a) (.p 0) (.t b) (.p 0)= -exp (-4*A y)*D a b:=by
  have da:=Filter.Eventually.self_of_nhds nA
  have conn(k i j:Ix):connection A y k i j=0:=by
    rw [connection_components da,u0,Gamma_zero]
  unfold cartRiemann
  simp only [actual_connection_jet nA du,conn,u0,dΓ,ηm,η,ite_true,Pi.zero_apply,
    mul_zero,sub_zero,add_zero,tot,Finset.sum_const_zero]
  ring

/-- Contract exactly the measured coordinate metric with the literal
unit orthonormal time and transverse-frame vectors. -/
def orthTidal(A:D3Transverse→ℝ)(y:D3Transverse)(a b:Fin 6):ℝ:=
  (exp (A y))^2*(exp (-A y))^2*
    metric (A y) (.t a) (.t a)*cartRiemann A y (.t a) (.p 0) (.t b) (.p 0)

theorem critical_orth_tidal {A:D3Transverse→ℝ} {u:D3Transverse→Der}
    {y:D3Transverse} {D:Hess}
    (nA:∀ᶠ w in 𝓝 y,∀r,HasDerivAt (fun s:ℝ=>A (w+s•transverseAxis r)) (u w r) 0)
    (du:∀a r,HasDerivAt (fun s:ℝ=>u (y+s•transverseAxis r) a) (D a r) 0)
    (u0:u y=0)(a b:Fin 6):
    orthTidal A y a b= -exp (-2*A y)*D a b:=by
  rw [orthTidal,critical_mixed_riemann nA du u0,metric,kd,if_pos rfl,mul_one]
  have F:exp (A y)^2*exp (-A y)^2=1:=by
    rw [←mul_pow,←exp_add,add_neg_cancel,exp_zero,one_pow]
  rw [F,one_mul]
  calc
    _= -(exp (2*A y)*exp (-4*A y))*D a b:=by ring
    _=_:=by rw [←exp_add,show 2*A y + -4*A y= -2*A y by ring]

#print axioms actual_connection_jet
#print axioms critical_mixed_riemann
#print axioms critical_orth_tidal
end AdS5CFT4.Moduli.Warp
