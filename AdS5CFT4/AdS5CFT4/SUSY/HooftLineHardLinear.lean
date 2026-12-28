import AdS5CFT4.SUSY.HooftLineAngularSource
/-! True angular operator for arbitrary linear-polynomial
times the measured scalar monopole envelope. This generalizes
the existing fixed Jacobi eigenmode proof only as needed for
Cartesian vector components: multiplying by the physical
normal n and taking its charged tangent-gradient introduces
degree ≤1. Reuse actual prefactor jets and conjugacy. -/
noncomputable section
open Filter
open scoped Topology
namespace AdS5CFT4.SUSY.HooftLine
open AdS4CFT3.GlobalSpectrum (prefactor logPrefactor logPrefactorDeriv prefactor_hasDerivAt prefactor_second)
def linEnv(p m:ℤ)(c d u:ℝ):ℝ:=envelope p m u*(c+d*u)
def linD(p m:ℤ)(c d u:ℝ):ℝ:=envelope p m u*(d+logPrefactor (b p m) (a m) u*(c+d*u))
theorem actual_linD(p m:ℤ)(c d:ℝ){u:ℝ}(hu:0<u)(hv:u<1):
 HasDerivAt (linEnv p m c d) (linD p m c d u) u:=by
 have D:=((hasDerivAt_id u).const_mul d).const_add c
 have E:HasDerivAt (fun x=>c+d*x) d u:=by simpa using D
 have H:=(prefactor_hasDerivAt (b p m) (a m) hu hv).mul E
 convert H using 1
 · rfl
 · unfold linD envelope;ring
theorem actual_linDD(p m:ℤ)(c d:ℝ){u:ℝ}(hu:0<u)(hv:u<1):
 HasDerivAt (deriv (linEnv p m c d))
 (envelope p m u*(2*logPrefactor (b p m) (a m) u*d+
   (logPrefactor (b p m) (a m) u^2+logPrefactorDeriv (b p m) (a m) u)*(c+d*u))) u:=by
 let h:=prefactor (b p m) (a m)
 let l:=logPrefactor (b p m) (a m)
 have hd:=prefactor_hasDerivAt (b p m) (a m) hu hv
 have hdd:=prefactor_second (b p m) (a m) hu hv
 have E:HasDerivAt (fun x=>c+d*x) d u:=by simpa using (((hasDerivAt_id u).const_mul d).const_add c)
 have H:HasDerivAt (fun x=>deriv h x*(c+d*x)+h x*d)
  (((l u^2+logPrefactorDeriv (b p m) (a m) u)*h u*(c+d*u)+deriv h u*d)+(l u*h u)*d) u:=
  ((hdd.mul E).add (hd.mul_const d))
 have Eq:deriv (linEnv p m c d)=ᶠ[𝓝 u]fun x=>deriv h x*(c+d*x)+h x*d:=by
  filter_upwards [isOpen_Ioo.mem_nhds (show u∈Set.Ioo (0:ℝ) 1 from ⟨hu,hv⟩)] with x hx
  have D:HasDerivAt h (l x*h x) x:=prefactor_hasDerivAt _ _ hx.1 hx.2
  rw [(actual_linD p m c d hx.1 hx.2).deriv,D.deriv]
  change h x*(d+l x*(c+d*x))=_
  ring
 apply (H.congr_of_eventuallyEq Eq).congr_deriv
 rw [hd.deriv]
 change _=h u*(2*l u*d+(l u^2+logPrefactorDeriv (b p m) (a m) u)*(c+d*u))
 ring
def linShift(p m:ℤ)(c d u:ℝ):ℝ:=
 -((a m:ℝ)+1-((a m:ℝ)+b p m+2)*u)*d+
 shell (a m) (b p m) 0*(shell (a m) (b p m) 0+1)*(c+d*u)
theorem actual_lin_angular(p m:ℤ)(c d:ℝ){u:ℝ}(hu:0<u)(hv:u<1):
 angularJet p m u (linEnv p m c d u) (deriv (linEnv p m c d) u)
 (deriv (deriv (linEnv p m c d)) u)+(p:ℝ)^2/4*linEnv p m c d u=
 envelope p m u*linShift p m c d u:=by
 rw [(actual_linD p m c d hu hv).deriv,(actual_linDD p m c d hu hv).deriv]
 unfold linEnv linD
 have E:angularJet p m u (envelope p m u*(c+d*u))
  (envelope p m u*(d+logPrefactor (b p m) (a m) u*(c+d*u)))
  (envelope p m u*(2*logPrefactor (b p m) (a m) u*d+
    (logPrefactor (b p m) (a m) u^2+logPrefactorDeriv (b p m) (a m) u)*(c+d*u)))=
  envelope p m u*angularJet p m u (c+d*u) (d+logPrefactor (b p m) (a m) u*(c+d*u))
  (0+2*logPrefactor (b p m) (a m) u*d+
    (logPrefactor (b p m) (a m) u^2+logPrefactorDeriv (b p m) (a m) u)*(c+d*u)):=by
  unfold angularJet;ring
 rw [E,actual_angular_conjugacy p m hu hv]
 unfold linShift
 ring
#print axioms actual_linD
#print axioms actual_linDD
#print axioms actual_lin_angular
end AdS5CFT4.SUSY.HooftLine
