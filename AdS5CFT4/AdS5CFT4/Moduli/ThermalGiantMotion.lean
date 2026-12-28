import AdS5CFT4.Moduli.ThermalGiantLegendre
/-! Genuine exterior motion after the internal angular Legendre
transform. At fixed spherical latitude the reduced action is
precisely that of a massive exterior particle. The selected
internal charge minimum M=J/N therefore has the same external
mass shell as the corresponding ten-dimensional null ray,
even though the background is nonsupersymmetric. -/
noncomputable section
namespace AdS5CFT4.Moduli.ThermalGiant
open Real Set Filter
open scoped Topology
open GlobalBlackNull
open AdS5CFT4.Protected.D3

def extLag(μ y s dy dφ dθ p:ℝ):ℝ:= -fixedR μ y s dy dφ dθ p
def momY(μ y s dy dφ dθ p:ℝ):ℝ:=sphereH s p*dy/(4*y*lapse μ y*sqrt (clockA μ y dy dφ dθ))
def momPhi(μ y s dy dφ dθ p:ℝ):ℝ:=sphereH s p*y*dφ/sqrt (clockA μ y dy dφ dθ)
def momTheta(μ y s dy dφ dθ p:ℝ):ℝ:=sphereH s p*dθ/sqrt (clockA μ y dy dφ dθ)
def extEnergy(μ y s dy dφ dθ p:ℝ):ℝ:=
    dy*momY μ y s dy dφ dθ p+dφ*momPhi μ y s dy dφ dθ p+
      dθ*momTheta μ y s dy dφ dθ p-extLag μ y s dy dφ dθ p

theorem actual_y_momentum{μ y s dy dφ dθ p:ℝ}(Ap:0 < clockA μ y dy dφ dθ):
    HasDerivAt (fun w=>extLag μ y s w dφ dθ p) (momY μ y s dy dφ dθ p) dy:=by
  have A:=((((hasDerivAt_id' dy).pow 2).div_const (4*y*lapse μ y)).const_sub (lapse μ y)).sub_const (y*dφ^2+dθ^2)
  have H:0 < lapse μ y-dy^2/(4*y*lapse μ y)-(y*dφ^2+dθ^2):=by unfold clockA at Ap;linarith
  have D:=((A.sqrt H.ne').mul_const (sphereH s p)).neg
  unfold extLag fixedR momY clockA
  convert D using 1
  · funext w
    rw [show lapse μ y-w^2/(4*y*lapse μ y)-y*dφ^2-dθ^2=lapse μ y-w^2/(4*y*lapse μ y)-(y*dφ^2+dθ^2) by ring]
    simp only [Pi.neg_apply,Pi.pow_apply]
  · simp only [Pi.pow_apply]
    rw [show lapse μ y-dy^2/(4*y*lapse μ y)-y*dφ^2-dθ^2=lapse μ y-dy^2/(4*y*lapse μ y)-(y*dφ^2+dθ^2) by ring]
    ring
theorem actual_phi_momentum{μ y s dy dφ dθ p:ℝ}(Ap:0 < clockA μ y dy dφ dθ):
    HasDerivAt (fun w=>extLag μ y s dy w dθ p) (momPhi μ y s dy dφ dθ p) dφ:=by
  have A:=((((hasDerivAt_id' dφ).pow 2).const_mul y).const_sub (lapse μ y-dy^2/(4*y*lapse μ y))).sub_const (dθ^2)
  have D:=((A.sqrt Ap.ne').mul_const (sphereH s p)).neg
  unfold extLag fixedR momPhi clockA
  apply D.congr_deriv
  simp only [Pi.pow_apply]
  ring
theorem actual_theta_momentum{μ y s dy dφ dθ p:ℝ}(Ap:0 < clockA μ y dy dφ dθ):
    HasDerivAt (fun w=>extLag μ y s dy dφ w p) (momTheta μ y s dy dφ dθ p) dθ:=by
  have A:=((hasDerivAt_id' dθ).pow 2).const_sub (lapse μ y-dy^2/(4*y*lapse μ y)-y*dφ^2)
  have D:=((A.sqrt Ap.ne').mul_const (sphereH s p)).neg
  unfold extLag fixedR momTheta clockA
  apply D.congr_deriv
  simp only [Pi.pow_apply]
  ring

theorem actual_ext_energy{μ y s dy dφ dθ p:ℝ}(Ap:0 < clockA μ y dy dφ dθ)
    (yp:0 < y)(Fp:0 < lapse μ y):
    extEnergy μ y s dy dφ dθ p=sphereH s p*lapse μ y/sqrt (clockA μ y dy dφ dθ):=by
  unfold extEnergy momY momPhi momTheta extLag fixedR
  have C:0 < sqrt (clockA μ y dy dφ dθ):=sqrt_pos.mpr Ap
  field_simp [yp.ne',Fp.ne',C.ne']
  rw [sq_sqrt Ap.le]
  unfold clockA
  field_simp [yp.ne',Fp.ne'] <;>ring

theorem actual_ext_mass_shell{μ y s dy dφ dθ p:ℝ}(Ap:0 < clockA μ y dy dφ dθ)
    (yp:0 < y)(Fp:0 < lapse μ y):
    extEnergy μ y s dy dφ dθ p^2=lapse μ y*(sphereH s p^2+
      4*y*lapse μ y*momY μ y s dy dφ dθ p^2+
      momPhi μ y s dy dφ dθ p^2/y+momTheta μ y s dy dφ dθ p^2):=by
  rw [actual_ext_energy Ap yp Fp]
  unfold momY momPhi momTheta
  simp only [div_pow,mul_pow,sq_sqrt Ap.le]
  field_simp [yp.ne',Fp.ne',Ap.ne']
  unfold clockA
  field_simp [yp.ne',Fp.ne'] <;>ring

theorem selected_ext_mass_shell{μ y dy dφ p:ℝ}
    (pp:0 < p)(p1:p<1)(yp:0 < y)(Fp:0 < lapse μ y)(Ap:0 < clockA μ y dy dφ 0):
    extEnergy μ y p dy dφ 0 p^2=lapse μ y*(p^2+
      4*y*lapse μ y*momY μ y p dy dφ 0 p^2+
      momPhi μ y p dy dφ 0 p^2/y):=by
  have S: sphereH p p=p:=(sphere_bound pp p1 pp.le).2.mpr rfl
  rw [actual_ext_mass_shell Ap yp Fp,S]
  simp [momTheta]

theorem actual_static_radial_force{μ y s p:ℝ}(yp:0 < y)(Fp:0 < lapse μ y):
    HasDerivAt (fun u=>extLag μ u s 0 0 0 p)
      (-(sphereH s p)*lapseD μ y/(2*sqrt (lapse μ y))) y:=by
  have D:=(((lapse_jet μ yp.ne').sqrt Fp.ne').mul_const (sphereH s p)).neg
  unfold extLag fixedR clockA
  simp only [zero_pow (by decide:2≠0),zero_div,mul_zero,sub_zero]
  apply D.congr_deriv
  ring

theorem no_static_exterior_equilibrium{μ y s p:ℝ}
    (μ0:0 ≤ μ)(yp:0 < y)(Fp:0 < lapse μ y)(hs:0 < s)(h1:s<1):
    deriv (fun u=>extLag μ u s 0 0 0 p) y<0 ∧
      deriv (fun w=>extLag μ y s w 0 0 p) 0=0:=by
  have M:=sphere_mass_positive hs h1 p
  have V:0 < lapseD μ y:=by unfold lapseD;positivity
  have A:0 < clockA μ y 0 0 0:=by simpa [clockA] using Fp
  rw [(actual_static_radial_force yp Fp (s:=s) (p:=p)).deriv,(actual_y_momentum (s:=s) (p:=p) A).deriv]
  constructor
  · have P:0 < 2*sqrt (lapse μ y):=by positivity
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos M) V) P
  · simp [momY]

#print axioms actual_ext_mass_shell
#print axioms selected_ext_mass_shell
#print axioms no_static_exterior_equilibrium
end AdS5CFT4.Moduli.ThermalGiant
