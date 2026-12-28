import AdS5CFT4.SUSY.ShortRecombineJointPrimary

/-! Both independent near-wall excitations in the same
unitary radial representation. Their actual nested norm products
are derived from cross-corner primary preservation, not assumed
a factorization of an interacting Hilbert space. -/
noncomputable section
namespace AdS5CFT4.SUSY.Super.Gap
variable {V:Type*}[NormedAddCommGroup V][InnerProductSpace ℂ V]
variable {side:Bool}{R:Rep side V}{T:Rep (!side) V}
variable (E:JointLaw R T){v:V}{k j m l:ℝ}
variable (p:Primary R v k j)(r:Primary T v m l)

def lowFactor(k j:ℝ):ℝ:=(2*j)*(2*j+1)*gapEps k j
def secondFactor(k j:ℝ):ℝ:=(k+j)*gapEps k j

include E p r
theorem joint_low_low_norm:
 ‖lowDesc T (lowDesc R v j) l‖^2=
 lowFactor m l*lowFactor k j*‖v‖^2:=by
 rw [low_norm (low_preserves_other_primary R T E r j),low_norm p]
 unfold lowFactor gapEps;ring

theorem joint_second_low_norm:
 ‖lowDesc T (secondDesc R v) l‖^2=
 lowFactor m l*secondFactor k j*‖v‖^2:=by
 rw [low_norm (second_preserves_other_primary R T E r),second_norm_general p]
 unfold lowFactor secondFactor gapEps;ring

theorem joint_low_second_norm:
 ‖secondDesc T (lowDesc R v j)‖^2=
 secondFactor m l*lowFactor k j*‖v‖^2:=by
 rw [second_norm_general (low_preserves_other_primary R T E r j),low_norm p]
 unfold lowFactor secondFactor gapEps;ring

theorem joint_second_second_norm:
 ‖secondDesc T (secondDesc R v)‖^2=
 secondFactor m l*secondFactor k j*‖v‖^2:=by
 rw [second_norm_general (second_preserves_other_primary R T E r),second_norm_general p]
 unfold secondFactor;ring

theorem joint_low_low_nonzero(hv:v≠0)(hj:0<j)(hl:0<l)
 (hk:0<gapEps k j)(hm:0<gapEps m l):
 lowDesc T (lowDesc R v j) l≠0:=by
 exact low_nonzero (low_preserves_other_primary R T E r j) (low_nonzero p hv hj hk) hl hm

theorem joint_second_second_nonzero(hv:v≠0)(hj:j=0)(hl:l=0)
 (hk:1<k)(hm:1<m):
 secondDesc T (secondDesc R v)≠0:=by
 exact scalar_second_nonzero (second_preserves_other_primary R T E r)
   (scalar_second_nonzero p hv hj hk) hl hm

/-- In particular each of the nonzero normalized double
descendants already has the exact local other-corner
lowering strength. The selected first corner is treated with
its own ordering/sign, not by assuming both odd states commute. -/
theorem joint_low_low_other_SUP(hv:v≠0)(hj:0<j)(hl:0<l)
 (hk:0<gapEps k j)(hm:0<gapEps m l):
 ‖unitize (lowDesc T (lowDesc R v j) l)‖=1∧
 ‖S T 0 (unitize (lowDesc T (lowDesc R v j) l))‖^2+
 ‖S T 1 (unitize (lowDesc T (lowDesc R v j) l))‖^2=gapEps m l:=
 low_unitized_SUP (low_preserves_other_primary R T E r j) (low_nonzero p hv hj hk) hl hm

theorem joint_second_second_other_SUP(hv:v≠0)(hj:j=0)(hl:l=0)
 (hk:1<k)(hm:1<m):
 ‖unitize (secondDesc T (secondDesc R v))‖=1∧
 ‖S T 0 (unitize (secondDesc T (secondDesc R v)))‖^2+
 ‖S T 1 (unitize (secondDesc T (secondDesc R v)))‖^2=2*(m-1):=
 scalar_unitized_SUP (second_preserves_other_primary R T E r)
   (scalar_second_nonzero p hv hj hk) hl hm

#print axioms joint_low_low_norm
#print axioms joint_second_low_norm
#print axioms joint_low_second_norm
#print axioms joint_second_second_norm
#print axioms joint_low_low_nonzero
#print axioms joint_second_second_nonzero
#print axioms joint_low_low_other_SUP
#print axioms joint_second_second_other_SUP
end AdS5CFT4.SUSY.Super.Gap
