import AdS5CFT4.Moduli.D3VolumeWarpEH
/-! Real simultaneous breathing and axion/dilaton dependence in the
fixed-five-form diagonal Einstein-frame ansatz. Actual inverse
metric, all radial partial jets, covariant scalar Hessian and
angular volume reduction, not separate postulated decouplings.
The canonical IIB scalar kinetic metric is dφ²+e^(2φ)dχ². -/
noncomputable section
namespace AdS5CFT4.Moduli.VolumeWarp
open Localized Ix Real Filter MeasureTheory
open scoped Topology BigOperators
def tauKin(p q φ:ℝ):ℝ:=(p^2+exp (2*φ)*q^2)/2
def tauCov (φ χ:ℝ→ℝ)(t:ℝ)(i j:Ix):ℝ:=
    (part i φ t*part j φ t+exp (2*φ t)*part i χ t*part j χ t)/2
def tauMixed (L:ℝ)(A U φ χ:ℝ→ℝ)(t:ℝ)(i j:Ix):ℝ:=
    sum10 (fun k=>ginv (outerWarp A U t) (baseWarp U t) (innerWarp L U t) i k*tauCov φ χ t k j)
def scalarDot10 (L:ℝ)(A U f h:ℝ→ℝ)(t:ℝ):ℝ:=
    sum10 (fun i=>sum10 (fun j=>ginv (outerWarp A U t) (baseWarp U t) (innerWarp L U t) i j*part i f t*part j h t))
def scalarHess10 (L:ℝ)(A U f:ℝ→ℝ)(t:ℝ)(i j:Ix):ℝ:=
    part i (fun s=>part j f s) t-
      sum10 (fun k=>connection (outerWarp A U) (baseWarp U) (innerWarp L U) t k i j*part k f t)
def scalarLaplace10 (L:ℝ)(A U f:ℝ→ℝ)(t:ℝ):ℝ:=
    sum10 (fun i=>sum10 (fun j=>ginv (outerWarp A U t) (baseWarp U t) (innerWarp L U t) i j*scalarHess10 L A U f t i j))
theorem actual_tau_mixed (L:ℝ)(A U φ χ:ℝ→ℝ)(t:ℝ)(i j:Ix):
    tauMixed L A U φ χ t i j=
      if i=r∧j=r then exp (10*U t/3)*tauKin (deriv φ t) (deriv χ t) (φ t) else 0:=by
  unfold tauMixed tauCov tauKin
  have B:(E (baseWarp U t))⁻¹=exp (10*U t/3):=Ebase_inv (U t)
  cases i<;>cases j<;>simp [sum10,ginv,part,B]
  all_goals try ring
theorem actual_scalar_dot (L:ℝ)(A U f h:ℝ→ℝ)(t:ℝ):
    scalarDot10 L A U f h t=exp (10*U t/3)*deriv f t*deriv h t:=by
  unfold scalarDot10
  have B:(E (baseWarp U t))⁻¹=exp (10*U t/3):=Ebase_inv (U t)
  simp [sum10,ginv,part,B]
theorem actual_part_hess {R t:ℝ}(ht:R<t){f fp:ℝ→ℝ}{fpp:ℝ}
    (hf:∀z>R,HasDerivAt f (fp z) z)(hfp:HasDerivAt fp fpp t)(i j:Ix):
    part i (fun z=>part j f z) t=if i=r∧j=r then fpp else 0:=by
  cases i<;>cases j<;>simp [part]
  have E:(fun z=>deriv f z)=ᶠ[𝓝 t] fp:=(lt_mem_nhds ht).mono (fun z hz=>(hf z hz).deriv)
  rw [E.deriv_eq,hfp.deriv]
theorem actual_scalar_laplacian {L R t:ℝ}(ht:R<t)
    {A U Ap Up f fp:ℝ→ℝ}{fpp:ℝ}
    (dA:HasDerivAt A (Ap t) t)(dU:HasDerivAt U (Up t) t)
    (hf:∀z>R,HasDerivAt f (fp z) z)(hfpp:HasDerivAt fp fpp t):
    scalarLaplace10 L A U f t=exp (10*U t/3)*(fpp+4*Ap t*fp t):=by
  have jA:=outerWarp_jet dA dU
  have jB:=baseWarp_jet dU
  have jC:=innerWarp_jet L dU
  have D:=actual_connection jA jB jC
  have e(i j:Ix):sum10 (fun k=>connection (outerWarp A U) (baseWarp U) (innerWarp L U) t k i j*part k f t)=
      Gamma (outerWarp A U t) (baseWarp U t) (innerWarp L U t)
      (Ap t-5*Up t/3) (-5*Up t/3) (Up t) r i j*fp t:=by
    unfold sum10 part
    simp only [D,(hf t ht).deriv]
    simp
  have row(i j:Ix):
      ginv (outerWarp A U t) (baseWarp U t) (innerWarp L U t) i j*
        scalarHess10 L A U f t i j =
      if i=j then (E (baseWarp U t))⁻¹*
        (match i with
         | r=>fpp+5*Up t/3*fp t
         | x _=>(Ap t-5*Up t/3)*fp t
         | s _=>Up t*fp t)
      else 0:=by
    unfold scalarHess10
    rw [actual_part_hess ht hf hfpp,e]
    cases i<;>cases j<;>simp [ginv,Gamma,Localized.δ,eta_sq]
    all_goals try split_ifs
    all_goals try simp_all [Localized.δ]
    all_goals try rw [←mul_assoc,eta_sq,one_mul]
    all_goals field_simp [(Epos _).ne'] <;>try ring
    all_goals simp [pow_two,eta_sq]
  unfold scalarLaplace10
  simp only [row,sum10]
  simp [Finset.sum_ite_eq,Finset.sum_ite_eq',Finset.sum_const]
  rw [show (E (baseWarp U t))⁻¹=exp (10*U t/3) from Ebase_inv (U t)]
  ring
/-- Exact scalar action density cancellation: the inverse external
metric supplies e^(10U/3), the true 10d volume e^(−10U/3).
No breathing-dependent factor is left in the τ kinetic term. -/
theorem actual_tau_density {L:ℝ}(lp:0<L)(A U φ χ:ℝ→ℝ)(t:ℝ)
    (G:AdS5CFT4.Moduli.Metric5):
    measuredEH L (U t)
      ((scalarDot10 L A U φ φ t+exp (2*φ t)*scalarDot10 L A U χ χ t)/2) G=
      π^3*L^5*sqrt |G.det| *tauKin (deriv φ t) (deriv χ t) (φ t):=by
  unfold measuredEH
  rw [actual_volume_density lp,actual_scalar_dot,actual_scalar_dot]
  simp [AdS5CFT4.Moduli.fiveSphere_area,smul_eq_mul,tauKin]
  have e:exp (-10*U t/3)*exp (10*U t/3)=1:=by rw [←exp_add,show -10*U t/3+10*U t/3=0 by ring,exp_zero]
  simp only [neg_mul] at e ⊢
  linear_combination (π^3*L^5*sqrt |G.det| *(deriv φ t^2+exp (2*φ t)*deriv χ t^2)/2)*e
#print axioms actual_tau_mixed
#print axioms actual_scalar_dot
#print axioms actual_scalar_laplacian
#print axioms actual_tau_density
end AdS5CFT4.Moduli.VolumeWarp
