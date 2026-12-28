import AdS5CFT4.Perturbative.StaticMagnonProfile
/-! Actual component jets of the smooth embedded sphere string, so
Virasoro and EOM use the true first and second partial derivatives. -/
noncomputable section
namespace AdS5CFT4.Perturbative.StaticMagnon.Modulus
open Real
variable (p:Modulus)

theorem time_jet(t s:ℝ)(i:Fin 3):HasDerivAt (fun u=>p.X u s i) (p.Xt t s i) t:=by
  have A:HasDerivAt (fun u:ℝ=>u/p.k) (1/p.k) t:=by simpa using (hasDerivAt_id t).div_const p.k
  fin_cases i
  · convert A.cos.const_mul (p.r s) using 1 <;> (try funext x) <;>simp [X,Xt] <;>ring
  · convert A.sin.const_mul (p.r s) using 1 <;> (try funext x) <;>simp [X,Xt] <;>ring
  · simpa [X,Xt] using hasDerivAt_const t (p.z s)

theorem space_jet(t s:ℝ)(i:Fin 3):HasDerivAt (fun u=>p.X t u i) (p.Xs t s i) s:=by
  fin_cases i
  · simpa [X,Xs] using (p.r_jet s).mul_const (cos (t/p.k))
  · simpa [X,Xs] using (p.r_jet s).mul_const (sin (t/p.k))
  · simpa [X,Xs] using p.z_jet s

def Xtt(t s:ℝ):Fin 3→ℝ:=![-p.r s*cos (t/p.k)/p.k^2,-p.r s*sin (t/p.k)/p.k^2,0]
def ar(s:ℝ):ℝ:= -p.r s*cos (p.phase s)^2-p.r s*p.z s^2/p.k^2
def az(s:ℝ):ℝ:= -p.z s*cos (p.phase s)^2+p.z s*p.r s^2/p.k^2
def Xss(t s:ℝ):Fin 3→ℝ:=![p.ar s*cos (t/p.k),p.ar s*sin (t/p.k),p.az s]

theorem time_second(t s:ℝ)(i:Fin 3):HasDerivAt (fun u=>p.Xt u s i) (p.Xtt t s i) t:=by
  have A:HasDerivAt (fun u:ℝ=>u/p.k) (1/p.k) t:=by simpa using (hasDerivAt_id t).div_const p.k
  fin_cases i
  · convert (A.sin.const_mul (-p.r s)).div_const p.k using 1 <;> (try funext x) <;>simp [Xt,Xtt] <;>ring
  · convert (A.cos.const_mul (p.r s)).div_const p.k using 1 <;> (try funext x) <;>simp [Xt,Xtt] <;>ring
  · simpa [Xt,Xtt] using hasDerivAt_const t (0:ℝ)

theorem space_second(t s:ℝ)(i:Fin 3):HasDerivAt (fun u=>p.Xs t u i) (p.Xss t s i) s:=by
  fin_cases i
  · simpa [Xs,Xss,ar] using (p.dr_jet s).mul_const (cos (t/p.k))
  · simpa [Xs,Xss,ar] using (p.dr_jet s).mul_const (sin (t/p.k))
  · simpa [Xs,Xss,az] using p.dz_jet s

theorem actual_EOM(t s:ℝ)(i:Fin 3):p.Xtt t s i-p.Xss t s i=
    (dot (p.Xs t s) (p.Xs t s)-dot (p.Xt t s) (p.Xt t s))*p.X t s i:=by
  rw [p.spatial_norm,p.time_norm]
  fin_cases i
  · simp [Xtt,Xss,X,ar]
    linear_combination cos (t/p.k)*p.radial_EOM s
  · simp [Xtt,Xss,X,ar]
    linear_combination sin (t/p.k)*p.radial_EOM s
  · simpa [Xtt,Xss,X,az] using p.axial_EOM s
end AdS5CFT4.Perturbative.StaticMagnon.Modulus
#print axioms AdS5CFT4.Perturbative.StaticMagnon.Modulus.actual_EOM
