import AdS5CFT4.Moduli.SE5DynamicChiralMatter
import AdS5CFT4.Moduli.SE5ChiralScalarClosure
noncomputable section
namespace AdS5CFT4.Moduli.SE5DynamicChiralEuler
open AdS5CFT4.Moduli.SE5DynamicChiralMatter
open AdS5CFT4.Moduli.SE5ChiralScalarClosure (s sJet eV eU eR actual_independent_Euler)
/-- Original independent kinetic in heavy normal direction at fixed
 external metric and original E,A,h,U,V, using e^(-4U)=1/s.
 Both original angular potential pieces have zero normal first jet. -/
def normalPath(r u x y dx dy P b c t:ℝ):ℝ:= -4/s r*mn r u x y dx dy P b c t-2/(s r)^2*(k r u x y dx dy P b c t)^2
def normalVariation(r u x y dx dy P b c:ℝ):ℝ:=
 -8/s r*(x*(c*u+r*b^2)+y*(b*u-r*b*c)+r*c*dx+r*b*dy)+64*r^3/(s r)^2*Q P b*(b*x-c*y)
lemma actual_normal_action_jet(r u x y dx dy P b c:ℝ):HasDerivAt (normalPath r u x y dx dy P b c) (normalVariation r u x y dx dy P b c) 0:=by
 have K0:k r u x y dx dy P b c 0= -4*r^2*Q P b:=by rw [actual_K1_path];ring
 have H:=((actual_MN_jet r u x y dx dy P b c).const_mul (-4/s r)).sub (((actual_K1_jet r u x y dx dy P b c).fun_pow 2).const_mul (2/(s r)^2))
 apply H.congr_deriv
 rw [K0];unfold linear normalVariation;norm_num <;>ring
/-- True original scalar kinetic along the nonlinear embedding.
 u=dρ, c=dΦ,b=e^Φ da,P=dθ−3A, Q=P−b/2; unit component.
 The squashing cross kinetic is −8(dU)² at V=−U. -/
def originalKin(r u P b c:ℝ):ℝ:=
 -8*((-2*r/s r)^2*u^2)-(b^2+c^2)/2-4/s r*mn r u 0 0 0 0 P b c 0-2/(s r)^2*(k r u 0 0 0 0 P b c 0)^2
theorem actual_hypermetric(r u P b c:ℝ)(hs:0<s r):
 originalKin r u P b c= -8/(s r)^2*(u^2+r^2*(Q P b)^2)-(b^2+c^2)/(2*s r):=by
 unfold originalKin;rw [actual_MN_path,actual_K1_path];simp only [zero_mul,zero_pow (by decide:2≠0),add_zero,mul_zero]
 unfold base;field_simp [hs.ne'];unfold s;ring
lemma actual_div_coefficient(r:ℝ)(hs:0<s r):HasDerivAt (fun v=>v/s v) ((1+4*r^2)/(s r)^2) r:=by
 apply (((hasDerivAt_id' r).div (sJet r) hs.ne')).congr_deriv
 field_simp [hs.ne'];unfold s;ring
/-- Lorentzian contraction symbols: Dc=div c, Db=div b,
 uc=dρ·c, ub=dρ·b, b2=|b|², bc=b·c, Qb=Q·b,Qc=Q·c,
 T=div(ρ²/s² Q). From literal effective kinetic, the retained
 axion Euler row is here multiplied by e^(−Φ). The phase
 row is 16T. Normal variations independently integrate dX,dY
 by parts with derivative of ρ/s above. -/
def PhiRow(r Dc uc b2 Qb:ℝ):ℝ:=Dc/s r+8*r/(s r)^2*uc-b2/s r+8*r^2/(s r)^2*Qb
def scaledAxionRow(r Db ub bc Qc T:ℝ):ℝ:=Db/s r+8*r/(s r)^2*ub+bc/s r-8*T-8*r^2/(s r)^2*Qc
def thetaRow(T:ℝ):ℝ:=16*T
def normalX(r Dc uc b2 Qb:ℝ):ℝ:=
 8*(r/s r*Dc+(1+4*r^2)/(s r)^2*uc)-8/s r*(uc+r*b2)+64*r^3/(s r)^2*Qb
def normalY(r Db ub bc Qc:ℝ):ℝ:=
 8*(r/s r*Db+(1+4*r^2)/(s r)^2*ub)-8/s r*(ub-r*bc)-64*r^3/(s r)^2*Qc
/-- Original discarded heavy complex Euler equations, not merely
 the variational equations on the constrained scalar manifold. -/
theorem actual_independent_heavy_normals(r Dc uc b2 Qb Db ub bc Qc T:ℝ)(hs:0<s r):
 normalX r Dc uc b2 Qb=8*r*PhiRow r Dc uc b2 Qb ∧
 normalY r Db ub bc Qc=8*r*(scaledAxionRow r Db ub bc Qc T+thetaRow T/2):=by
 constructor
 · unfold normalX PhiRow;field_simp [hs.ne'];unfold s;ring
 · unfold normalY scaledAxionRow thetaRow;field_simp [hs.ne'];unfold s;ring
/-- Additional tau-gradient source H=|dΦ|²+|e^Φda|² in the
 original independent metric U row and radial row. The potential
 and V row are unchanged from original SE5ChiralScalarClosure. -/
theorem actual_dynamic_breathing(r X Y B H f2:ℝ)(hs:0<s r):
 eV r f2 f2=0 ∧ eU r X Y B f2 f2+8*r^2/s r*H= -2*r*(eR r X Y B-4*r/s r*H):=by
 obtain ⟨V,U⟩:=actual_independent_Euler r X Y B f2 hs
 exact ⟨V,by rw [U];ring⟩
#print axioms actual_normal_action_jet
#print axioms actual_hypermetric
#print axioms actual_div_coefficient
#print axioms actual_independent_heavy_normals
#print axioms actual_dynamic_breathing
end AdS5CFT4.Moduli.SE5DynamicChiralEuler
