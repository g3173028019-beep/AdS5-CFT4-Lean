import AdS5CFT4.Gauge.VectorFullCanonical
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
/-! Planar neutral scalar/helicity-zero gravitational master perturbation.
The original Kodama–Ishibashi master equation is an explicit physical
reduction input (arXiv:1103.6148v2, eqs. 6.23–6.25b, 8.21–8.22).
For n=3, K=Q=0, L=r_h=1 and m=k², its actual radial potential is
specialized and S-deformed here. In particular its undeformed
log-boundary falloff is *not* the tensor falloff. -/
noncomputable section
namespace AdS5CFT4.Gauge.KIScalar
open Real Complex Set Filter
open AdS5CFT4.Gauge.ShearSpectral (black bpos)
open AdS5CFT4.Gauge.ShearSpectral.RealFrequency (exterior UP)
open AdS5CFT4.Gauge.TensorMomentum (df)
open AdS5CFT4.Gauge.MaxwellStatic (black_jet)
def H(m u:ℝ):ℝ:=m+6*u^2
def x(u:ℝ):ℝ:=u^2
def y(u:ℝ):ℝ:= -1/u^2
/-- Exactly U_- /64 specialized from the original charged expression. -/
def polynomial(m u:ℝ):ℝ:=
  (-135*x u^2+27*m*x u+m^2/4)*y u+
    81*x u^3+39*m*x u^2+9*m^2*x u/4+m^3
def potential(m u:ℝ):ℝ:=black u*polynomial m u/H m u^2
def g(m u:ℝ):ℝ:=1/(2*u)-12*u/H m u
def dg(m u:ℝ):ℝ:= -1/(2*u^2)-12/H m u+144*u^2/H m u^2
def S(m u:ℝ):ℝ:=black u*g m u
def Sd(m u:ℝ):ℝ:=df u*g m u+black u*dg m u
def eff(m u:ℝ):ℝ:=black u*m*(m-2*u^2)/H m u
theorem H_pos {m u:ℝ}(hm:0<m):0<H m u:=by unfold H;positivity
theorem H_jet(m u:ℝ):HasDerivAt (H m) (12*u) u:=by
  unfold H
  convert (((hasDerivAt_pow 2 u).const_mul 6).const_add m) using 1 <;>ring
theorem g_jet {m u:ℝ}(hm:0<m)(hu:0<u):HasDerivAt (g m) (dg m u) u:=by
  have N:2*u≠0:=by positivity
  have D:=((hasDerivAt_id' u).const_mul 2)
  have E:=((hasDerivAt_const u (1:ℝ)).div D N)
  have F:=(((hasDerivAt_id' u).const_mul 12).div (H_jet m u) (H_pos (u:=u) hm).ne')
  apply (E.sub F).congr_deriv
  unfold dg
  field_simp [hu.ne',(H_pos (u:=u) hm).ne'];ring
theorem S_jet {m u:ℝ}(hm:0<m)(hu:0<u):HasDerivAt (S m) (Sd m u) u:=
  (black_jet u).fun_mul (g_jet hm hu)
theorem true_S_deformation {m u:ℝ}(hm:0<m)(hu:0<u):
    potential m u-black u*Sd m u-S m u^2=eff m u:=by
  unfold potential polynomial x y Sd S eff g dg
  have N: H m u≠0:=(H_pos hm).ne'
  field_simp [N,hu.ne']
  unfold H black df
  ring
theorem actual_positive_potential {m u:ℝ}(hm:2<m)(hu:u∈exterior):0<eff m u:=by
  have M:0<m:=by linarith
  have B:=bpos ⟨hu.1.le,hu.2⟩
  have U:u^2<1:=by nlinarith [mul_pos hu.1 (sub_pos.mpr hu.2)]
  exact div_pos (mul_pos (mul_pos B M) (by linarith)) (H_pos M)
theorem actual_original_tortoise(m u:ℝ):
    Sd m u=deriv (S m) u → potential m u+(-black u)*deriv (S m) u-S m u^2=
      potential m u-black u*Sd m u-S m u^2:=by intro E;rw [←E];ring
#print axioms true_S_deformation
#print axioms actual_positive_potential
end AdS5CFT4.Gauge.KIScalar
