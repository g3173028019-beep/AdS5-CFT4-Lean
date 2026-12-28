import AdS5CFT4.SUSY.HooftLineJacobi
/-! Actual associated Jacobi conjugacy for a charged scalar in
the unit monopole sphere chart. The north φ momentum m−p u
is derived from the physical finite-colour covariant derivative.
Endpoint powers are the absolute integer north/south exponents,
not a chosen angular eigenvalue. -/
noncomputable section
namespace AdS5CFT4.SUSY.HooftLine
open AdS4CFT3.GlobalSpectrum (logPrefactor logPrefactorDeriv)
def angularJet(p m:ℤ)(u f df ddf:ℝ):ℝ:=
 -w u*ddf-(1-2*u)*df+((m:ℝ)-(p:ℝ)*u)^2/(4*w u)*f
lemma abs_square(m:ℤ):((m.natAbs:ℕ):ℝ)^2=(m:ℝ)^2:=by
 cases m <;>simp <;>ring
theorem magnetic_split(p m:ℤ){u:ℝ}(hu:0<u)(hv:u<1):
 ((m:ℝ)-(p:ℝ)*u)^2/(4*w u)=
 (a m:ℝ)^2/(4*u)+(b p m:ℝ)^2/(4*(1-u))-(p:ℝ)^2/4:=by
 rw [a,b,abs_square,abs_square]
 unfold w
 push_cast
 field_simp [hu.ne',(sub_pos.mpr hv).ne'] <;>ring
theorem actual_angular_conjugacy(p m:ℤ){u:ℝ}(hu:0<u)(hv:u<1)(f df ddf:ℝ):
 angularJet p m u f (df+logPrefactor (b p m) (a m) u*f)
 (ddf+2*logPrefactor (b p m) (a m) u*df+
   (logPrefactor (b p m) (a m) u^2+logPrefactorDeriv (b p m) (a m) u)*f)=
 -(w u*ddf+((a m:ℝ)+1-((a m:ℝ)+b p m+2)*u)*df)+
 (shell (a m) (b p m) 0*(shell (a m) (b p m) 0+1)-(p:ℝ)^2/4)*f:=by
 unfold angularJet
 rw [magnetic_split p m hu hv]
 unfold w logPrefactor logPrefactorDeriv shell
 push_cast
 field_simp [hu.ne',(sub_pos.mpr hv).ne'] <;>ring
#print axioms magnetic_split
#print axioms actual_angular_conjugacy
end AdS5CFT4.SUSY.HooftLine
