import AdS5CFT4.SUSY.RecombinePairCasimir
import AdS5CFT4.Protected.KonishiN1Descendant
/-! The particular physical Konishi double wall in the genuine
radial PSU representation: scalar singlet Δ=2+γ, jL=jR=0.
The earlier general joint action is specialized to this actual
case. Relative normalization of the superspace second pair is
calibrated by the measured N=1 Ward coefficient 16Δ(Δ−2).
The identification of the two rotated superspace odd pairs with
the selected opposite radial corners is explicitly an input;
the norm, charges and approach to null are then outputs. -/
noncomputable section
namespace AdS5CFT4.SUSY.Super.Gap
open BPS
variable {V:Type*}[NormedAddCommGroup V][InnerProductSpace ℂ V]
variable {A:Rep false V}{B:Rep true V}(M:JointLaw A B){v:V}{γ:ℝ}
variable (P:PhysicalDoublePrimary A B v (2+γ) 0 0 0 0 0)
include P
lemma konishi_primary_E:Primary A v (1+γ/2) 0:=by
 have H:=physical_E_primary P
 convert H using 1
 simp [eastLevel];ring
include M
lemma konishi_primary_W:Primary B v (1+γ/2) 0:=by
 have H:=physical_W_primary M P
 convert H using 1
 simp [westLevel];ring
theorem konishi_double_norm:
 ‖secondDesc B (secondDesc A v)‖^2=((1+γ/2)*(γ/2))^2*‖v‖^2:=by
 rw [joint_second_second_norm M (konishi_primary_E P) (konishi_primary_W M P)]
 unfold secondFactor gapEps
 ring
theorem konishi_null_at_wall(h:γ=0):secondDesc B (secondDesc A v)=0:=by
 have E:=konishi_double_norm M P
 rw [h] at E
 have Z:‖secondDesc B (secondDesc A v)‖=0:=by nlinarith
 exact norm_eq_zero.mp Z
theorem konishi_second_nonzero(hv:v≠0)(hg:0<γ):secondDesc B (secondDesc A v)≠0:=by
 exact joint_second_second_nonzero M (konishi_primary_E P) (konishi_primary_W M P)
  hv rfl rfl (by linarith) (by linarith)
theorem konishi_normalized_strength(hv:v≠0)(hg:0<γ):
 let w:=unitize (secondDesc B (secondDesc A v))
 ‖w‖=1∧
 (‖S A 0 w‖^2+‖S A 1 w‖^2=γ)∧
 (‖S B 0 w‖^2+‖S B 1 w‖^2=γ):=by
 have H:=double_scalar_selected_SUP M (konishi_primary_E P) (konishi_primary_W M P)
   hv rfl rfl (by linarith) (by linarith)
 convert H using 2 <;>ring
lemma konishi_parent_labels:physicalLabels A v (2+γ) 0 0 0 0:=by
 intro c
 cases c
 · simpa [CX,extCartan,values] using P.energy
 · simpa [CX,extCartan,values] using P.dynkin.1
 · simpa [CX,extCartan,values] using P.dynkin.2.1
 · simpa [CX,extCartan,values] using P.dynkin.2.2
 · change A.op (spin true) v=(0:ℂ) • v
   rw [M.common]
   exact P.spinW
theorem konishi_84_labels(E:ExtLaw A)(F:ExtLaw B):
 physicalLabels B (secondDesc B (secondDesc A v)) (4+γ) 2 0 2 0 ∧
 B.op (spin true) (secondDesc B (secondDesc A v))=0:=by
 have H:=double_second_actual_labels M E F (konishi_primary_E P) (konishi_primary_W M P) (konishi_parent_labels M P)
 have Z:2+γ+2=4+γ:=by ring
 rw [Z] at H
 simpa using H
omit M P
def wardSingleFactor(γ:ℝ):ℝ:=16*(2+γ)*γ
theorem ward_single_scale(γ:ℝ):
 wardSingleFactor γ=64*secondFactor (1+γ/2) 0:=by unfold wardSingleFactor secondFactor gapEps;ring
include P
theorem raw_east_scale_sq(hv:v≠0)(hg:0<γ)(c:ℝ)
 (ward:‖(c:ℂ) • secondDesc A v‖^2=wardSingleFactor γ*‖v‖^2):c^2=64:=by
 rw [norm_real_smul_sq,second_norm_general (konishi_primary_E P),ward_single_scale] at ward
 unfold secondFactor at ward
 have E:0<((1+γ/2)+0)*gapEps (1+γ/2) 0*‖v‖^2:=by
  unfold gapEps
  have Q:0<‖v‖:=norm_pos_iff.mpr hv
  have R:0<1+γ/2+0:=by linarith
  have S:0<1+γ/2-0-1:=by linarith
  positivity
 apply mul_right_cancel₀ E.ne'
 linear_combination ward
include M
theorem raw_west_scale_sq(hv:v≠0)(hg:0<γ)(c:ℝ)
 (ward:‖(c:ℂ) • secondDesc B v‖^2=wardSingleFactor γ*‖v‖^2):c^2=64:=by
 rw [norm_real_smul_sq,second_norm_general (konishi_primary_W M P),ward_single_scale] at ward
 unfold secondFactor at ward
 have E:0<((1+γ/2)+0)*gapEps (1+γ/2) 0*‖v‖^2:=by
  unfold gapEps
  have Q:0<‖v‖:=norm_pos_iff.mpr hv
  have R:0<1+γ/2+0:=by linarith
  have S:0<1+γ/2-0-1:=by linarith
  positivity
 apply mul_right_cancel₀ E.ne'
 linear_combination ward
theorem raw_double_ward_norm(hv:v≠0)(hg:0<γ)(c d:ℝ)
 (east:‖(c:ℂ) • secondDesc A v‖^2=wardSingleFactor γ*‖v‖^2)
 (west:‖(d:ℂ) • secondDesc B v‖^2=wardSingleFactor γ*‖v‖^2):
 ‖((c*d:ℝ):ℂ) • secondDesc B (secondDesc A v)‖^2=
 1024*γ^2*(1+γ/2)^2*‖v‖^2:=by
 rw [norm_real_smul_sq,konishi_double_norm M P,mul_pow,
   raw_east_scale_sq P hv hg c east,raw_west_scale_sq M P hv hg d west]
 ring
omit M P
theorem konishi_84_casimir_gap(γ:ℂ):
 pairEig (4+γ) 0 2 0-pairEig (2+γ) 0 0 0=4*γ:=by
 have H:=double_second_casimir_gap (2+γ) 0 0
 convert H using 1 <;>ring
#print axioms konishi_double_norm
#print axioms konishi_null_at_wall
#print axioms konishi_normalized_strength
#print axioms konishi_84_labels
#print axioms raw_double_ward_norm
#print axioms konishi_84_casimir_gap
end AdS5CFT4.SUSY.Super.Gap
