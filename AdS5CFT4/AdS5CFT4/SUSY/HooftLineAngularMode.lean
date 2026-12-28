import AdS5CFT4.SUSY.HooftLineAngularConjugacy
/-! Genuine derivatives of the charged regular Jacobi modes.
The same independently verified generic prefactor calculus is
reused, but the unit-sphere charged operator is the new one. -/
noncomputable section
open Polynomial Filter
open scoped Polynomial Topology
namespace AdS5CFT4.SUSY.HooftLine
open AdS4CFT3.GlobalSpectrum (prefactor logPrefactor logPrefactorDeriv prefactor_hasDerivAt prefactor_second)
def envelope(p m:ℤ)(u:ℝ):ℝ:=prefactor (b p m) (a m) u
def azimuthMode(p m:ℤ)(n:ℕ)(u:ℝ):ℝ:=envelope p m u*(jacobi (a m) (b p m) n).eval u
lemma envelope_pos(p m:ℤ){u:ℝ}(hu:0<u)(hv:u<1):0<envelope p m u:=by
 unfold envelope prefactor
 exact mul_pos (Real.rpow_pos_of_pos hu _) (Real.rpow_pos_of_pos (sub_pos.mpr hv) _)
theorem actual_mode_derivative(p m:ℤ)(n:ℕ){u:ℝ}(hu:0<u)(hv:u<1):
 HasDerivAt (azimuthMode p m n)
 (envelope p m u*((jacobi (a m) (b p m) n).derivative.eval u+
  logPrefactor (b p m) (a m) u*(jacobi (a m) (b p m) n).eval u)) u:=by
 have H:=(prefactor_hasDerivAt (b p m) (a m) hu hv).mul ((jacobi (a m) (b p m) n).hasDerivAt u)
 convert H using 1
 · rfl
 · unfold envelope;ring
theorem actual_mode_second(p m:ℤ)(n:ℕ){u:ℝ}(hu:0<u)(hv:u<1):
 HasDerivAt (deriv (azimuthMode p m n))
 (envelope p m u*((jacobi (a m) (b p m) n).derivative.derivative.eval u+
  2*logPrefactor (b p m) (a m) u*(jacobi (a m) (b p m) n).derivative.eval u+
  (logPrefactor (b p m) (a m) u^2+logPrefactorDeriv (b p m) (a m) u)*(jacobi (a m) (b p m) n).eval u)) u:=by
 let h:=prefactor (b p m) (a m)
 let P:=jacobi (a m) (b p m) n
 have hd:HasDerivAt h (logPrefactor (b p m) (a m) u*h u) u:=prefactor_hasDerivAt _ _ hu hv
 have hdd:=prefactor_second (b p m) (a m) hu hv
 have G:HasDerivAt (fun x=>deriv h x*P.eval x+h x*P.derivative.eval x)
  (((logPrefactor (b p m) (a m) u^2+logPrefactorDeriv (b p m) (a m) u)*h u*P.eval u+
    deriv h u*P.derivative.eval u)+
    (logPrefactor (b p m) (a m) u*h u*P.derivative.eval u+h u*P.derivative.derivative.eval u)) u:=
  ((hdd.mul (P.hasDerivAt u)).add (hd.mul (P.derivative.hasDerivAt u)))
 have Eq:deriv (azimuthMode p m n)=ᶠ[𝓝 u]fun x=>deriv h x*P.eval x+h x*P.derivative.eval x:=by
  filter_upwards [isOpen_Ioo.mem_nhds (show u∈Set.Ioo (0:ℝ) 1 from ⟨hu,hv⟩)] with x hx
  have D:HasDerivAt h (logPrefactor (b p m) (a m) x*h x) x:=prefactor_hasDerivAt _ _ hx.1 hx.2
  rw [(actual_mode_derivative p m n hx.1 hx.2).deriv,D.deriv]
  change h x*(P.derivative.eval x+logPrefactor (b p m) (a m) x*P.eval x)=_
  ring
 apply (G.congr_of_eventuallyEq Eq).congr_deriv
 rw [hd.deriv]
 change _=h u*(P.derivative.derivative.eval u+
  2*logPrefactor (b p m) (a m) u*P.derivative.eval u+
  (logPrefactor (b p m) (a m) u^2+logPrefactorDeriv (b p m) (a m) u)*P.eval u)
 ring
def j(p m:ℤ)(n:ℕ):ℝ:=shell (a m) (b p m) n
theorem actual_angular_spectrum(p m:ℤ)(n:ℕ){u:ℝ}(hu:0<u)(hv:u<1):
 angularJet p m u (azimuthMode p m n u) (deriv (azimuthMode p m n) u)
  (deriv (deriv (azimuthMode p m n)) u)=
 (j p m n*(j p m n+1)-(p:ℝ)^2/4)*azimuthMode p m n u:=by
 rw [(actual_mode_derivative p m n hu hv).deriv,(actual_mode_second p m n hu hv).deriv]
 let P:=jacobi (a m) (b p m) n
 have E:angularJet p m u (azimuthMode p m n u)
  (envelope p m u*(P.derivative.eval u+logPrefactor (b p m) (a m) u*P.eval u))
  (envelope p m u*(P.derivative.derivative.eval u+2*logPrefactor (b p m) (a m) u*P.derivative.eval u+
   (logPrefactor (b p m) (a m) u^2+logPrefactorDeriv (b p m) (a m) u)*P.eval u))=
  envelope p m u*angularJet p m u (P.eval u)
    (P.derivative.eval u+logPrefactor (b p m) (a m) u*P.eval u)
    (P.derivative.derivative.eval u+2*logPrefactor (b p m) (a m) u*P.derivative.eval u+
      (logPrefactor (b p m) (a m) u^2+logPrefactorDeriv (b p m) (a m) u)*P.eval u):=by
  unfold angularJet azimuthMode
  change _=_
  ring
 rw [E,actual_angular_conjugacy p m hu hv]
 unfold azimuthMode j shell
 have H:=actual_jacobi_eval (a m) (b p m) n u
 change _=_
 push_cast
 linear_combination -(envelope p m u)*H
#print axioms actual_mode_derivative
#print axioms actual_mode_second
#print axioms actual_angular_spectrum
end AdS5CFT4.SUSY.HooftLine
