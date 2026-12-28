import AdS5CFT4.Gauge.CoulombDiskCurrentStatic
/-! The eight mixed-plane broken R vectors on the two-disk Coulomb
wall. Original five-dimensional SL(6) matrix action as previously
stated, with coupling g=1/L. At linear transverse homogeneous
polarization there is no background gauge field or y-derivative
of the scalar background. The local unitary-gauge transverse
quadratic term is genuinely the DT Higgs mass, not a fitted
Schrödinger potential. Longitudinal scalar mixing is separate. -/
noncomputable section
namespace AdS5CFT4.Gauge.CoulombDiskBroken
open Real Matrix
open AdS5CFT4.Moduli.RGWall.Disk.CB
open AdS5CFT4.Gauge.CoulombDiskCurrent
open AdS5CFT4.Gauge.SO6
def kinetic(x:ℝ):ℝ:=1/x
def massSq(L x:ℝ):ℝ:=(1/L)^2*(x^2-1/x)^2
theorem actual_pair {x:ℝ}(hx:0<x)(i j:Fin 6)(hi:i.val<2)(hj:2≤j.val)(L b f:ℝ):
    gaugeDensity (T x) (plane i j f)= -kinetic x*f^2/4∧
    scalarDensity (T x) (cov (1/L) (plane i j b) (T x) 0)= -kinetic x*massSq L x*b^2/2:=by
  have ij:i≠j:=by intro e;have J:=congrArg Fin.val e;omega
  have E:=original_vector_pair (eig x) (fun i=>(eig_positive hx i).ne') i j ij (1/L) b f
  unfold T
  rw [E.1,E.2]
  simp only [eig,if_pos hi,if_neg (not_lt_of_ge hj)]
  unfold kinetic massSq
  constructor <;>field_simp [hx.ne'] <;>ring
theorem actual_normal_weight(L a z:ℝ):
    radialScale L a z*kinetic (xc L a z)=W L a (-1) z:=by
  unfold radialScale kinetic W logW
  rw [exp_add,neg_one_mul,exp_neg,exp_log (xc_pos L a z)]
  ring
theorem actual_expAC {L a z:ℝ}(hl:0<L)(ha:0<a)(hz:0<z):
    radialScale L a z=a/L*xc L a z*Real.cosh (k L a*z)/Real.sinh (k L a*z):=by
  have S:0<Real.sinh (k L a*z):=Real.sinh_pos_iff.mpr (mul_pos (kpos hl ha) hz)
  have C:0<Real.cosh (k L a*z):=Real.cosh_pos _
  unfold radialScale AC xc
  rw [exp_sub,exp_add,exp_log (by positivity :0<a/L),exp_log S]
  have E:Real.exp (Real.log (Real.cosh (k L a*z))/3)=
      Real.exp (-(2/3)*Real.log (Real.cosh (k L a*z)))*Real.cosh (k L a*z):=by
    calc _=Real.exp (-(2/3)*Real.log (Real.cosh (k L a*z))+Real.log (Real.cosh (k L a*z))):=by congr 1;ring
      _=_:=by rw [Real.exp_add,Real.exp_log C]
  rw [E];ring
theorem actual_weight {L a z:ℝ}(hl:0<L)(ha:0<a)(hz:0<z):
    W L a (-1) z=(a/L)*Real.cosh (k L a*z)/Real.sinh (k L a*z):=by
  rw [←actual_normal_weight,actual_expAC hl ha hz]
  unfold kinetic
  field_simp [(xc_pos L a z).ne'] <;>ring
theorem actual_mass_weight {L a z:ℝ}(hl:0<L)(ha:0<a)(hz:0<z):
    radialScale L a z^2*massSq L (xc L a z)=
      k L a^2*(Real.sinh (k L a*z)/Real.cosh (k L a*z))^2:=by
  let x:=xc L a z
  let c:=Real.cosh (k L a*z)
  let s:=Real.sinh (k L a*z)
  have X:0<x:=xc_pos L a z
  have C:0<c:=Real.cosh_pos _
  have S:0<s:=Real.sinh_pos_iff.mpr (mul_pos (kpos hl ha) hz)
  have E:x^3=1/c^2:=xc_cube L a z
  have G:c^2-s^2=1:=Real.cosh_sq_sub_sinh_sq _
  rw [actual_expAC hl ha hz]
  change (a/L*x*c/s)^2*((1/L)^2*(x^2-1/x)^2)=_
  have J:x*(x^2-1/x)=x^3-1:=by field_simp [X.ne'] <;>ring
  calc
    _=(a/L*c/s)^2*(1/L)^2*(x*(x^2-1/x))^2:=by ring
    _=_:=by
      rw [J,E];unfold k
      change (a/L*c/s)^2*(1/L)^2*(1/c^2-1)^2=(a/L^2)^2*(s/c)^2
      have R:1/c^2-1= -(s/c)^2:=by field_simp [C.ne'];nlinarith only [G]
      rw [R]
      field_simp [hl.ne',C.ne',S.ne'] <;>ring
theorem actual_same_total_potential {L a z:ℝ}(hl:0<L)(ha:0<a)(hz:0<z):
    schV L a (-1) z+radialScale L a z^2*massSq L (xc L a z)=commonV L a z:=by
  rw [physical_potential hl ha hz (-1),actual_mass_weight hl ha hz]
  have C:0<Real.cosh (k L a*z):=Real.cosh_pos _
  have S:0<Real.sinh (k L a*z):=Real.sinh_pos_iff.mpr (mul_pos (kpos hl ha) hz)
  unfold p commonV
  have G:Real.cosh (k L a*z)^2=Real.sinh (k L a*z)^2+1:=by nlinarith [Real.cosh_sq_sub_sinh_sq (k L a*z)]
  field_simp [C.ne',S.ne']
  ring_nf
  rw [show Real.cosh (k L a*z)^2=Real.sinh (k L a*z)^2+1 from G]
  ring
#print axioms actual_pair
#print axioms actual_mass_weight
#print axioms actual_same_total_potential
end AdS5CFT4.Gauge.CoulombDiskBroken
