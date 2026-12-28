import AdS5CFT4.SUSY.SchurIIBHarmonicJet
/-! On the sphere minus the antipode of e0, an explicit even Clifford
rotor transports the ordered north tangent frame to the actual tangent
plane. This supplies a local oriented frame rather than a spurious
global 5-coordinate frame. Complex algebra is used on the real slice
of x with inner x x=1; denominator is 2(1+x₀). -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.SphereSpin
def nvec:Vec:=axis 0
def nslash:Mat6:=slash nvec
def rot(x:Vec):Mat6:=1+slash x*nslash
def rotBack(x:Vec):Mat6:=1+nslash*slash x
def rotScale(x:Vec):ℂ:=2*(1+x 0)
lemma nunit:inner nvec nvec=1:=by rw [nvec,inner_axis_right];simp [axis]
lemma nsquare:nslash*nslash=1:=normal_square nvec nunit
lemma cross_normal(x:Vec):slash x*nslash+nslash*slash x=(2*x 0) • (1:Mat6):=by
 rw [nslash,cliff_symbol,nvec,inner_axis_right]
theorem rot_inverse(x:Vec)(h:inner x x=1):
 rot x*rotBack x=rotScale x • (1:Mat6) ∧ rotBack x*rot x=rotScale x • (1:Mat6):=by
 constructor
 · unfold rot rotBack rotScale
   have E:(1+slash x*nslash)*(1+nslash*slash x)=
      1+(slash x*nslash+nslash*slash x)+slash x*(nslash*nslash)*slash x:=by noncomm_ring
   rw [E,cross_normal,nsquare,mul_one,normal_square x h]
   module
 · unfold rot rotBack rotScale
   have E:(1+nslash*slash x)*(1+slash x*nslash)=
      1+(slash x*nslash+nslash*slash x)+nslash*(slash x*slash x)*nslash:=by noncomm_ring
   rw [E,cross_normal,normal_square x h,mul_one,nsquare]
   module
theorem rot_normal(x:Vec)(h:inner x x=1):rot x*nslash=slash x*rot x:=by
 unfold rot
 rw [add_mul,one_mul,mul_assoc,nsquare,mul_one,mul_add,mul_one,←mul_assoc,normal_square x h,one_mul]
 abel
def movingFrame(x:Vec)(i:Fin 5):Vec:=
 axis i.succ-(x i.succ/(1+x 0)) • (x+nvec)
lemma skew_axis(i:Fin 5):nslash*γ i.succ= -(γ i.succ*nslash):=by
 have E:=cliff 0 i.succ
 rw [if_neg (Ne.symm (Fin.succ_ne_zero i))] at E
 rw [nslash,nvec,slash_axis]
 exact eq_neg_of_add_eq_zero_left E
lemma x_axis_anti(x:Vec)(i:Fin 5):
 slash x*γ i.succ+γ i.succ*slash x=(2*x i.succ) • (1:Mat6):=by
 have E:=cliff_symbol x (axis i.succ)
 rw [slash_axis,inner_axis_right] at E
 exact E
lemma rotor_comm_axis(x:Vec)(i:Fin 5):
 rot x*γ i.succ=γ i.succ*rot x-(2*x i.succ) • nslash:=by
 have E:=x_axis_anti x i
 have H:slash x*γ i.succ=(2*x i.succ) • (1:Mat6)-γ i.succ*slash x:=eq_sub_of_add_eq E
 unfold rot
 rw [add_mul,one_mul,mul_assoc,skew_axis,mul_neg,←mul_assoc,H,sub_mul,
   smul_mul_assoc,one_mul,mul_add,mul_one]
 noncomm_ring
lemma normal_sum_rot(x:Vec)(h:inner x x=1):
 (slash x+nslash)*rot x=rotScale x • nslash:=by
 have X:=normal_square x h
 have Y:=cross_normal x
 have E:nslash*slash x=(2*x 0) • (1:Mat6)-slash x*nslash:=eq_sub_of_add_eq' Y
 unfold rot rotScale
 calc
  _=slash x+nslash+slash x*slash x*nslash+nslash*slash x*nslash:=by noncomm_ring
  _=2 • nslash+(2*x 0) • nslash:=by
   rw [X,one_mul,E,sub_mul,smul_mul_assoc,one_mul,mul_assoc,nsquare,mul_one]
   module
  _=_:=by module
theorem rot_tangent(x:Vec)(i:Fin 5)(h:inner x x=1)(hx:1+x 0≠0):
 rot x*γ i.succ=slash (movingFrame x i)*rot x:=by
 rw [rotor_comm_axis,movingFrame,slash_sub,slash_smul,slash_axis,slash_add,←show nslash=slash nvec from rfl,
   sub_mul,smul_mul_assoc,normal_sum_rot x h,smul_smul]
 have E:(x i.succ/(1+x 0))*rotScale x=2*x i.succ:=by unfold rotScale;field_simp [hx] <;>ring
 rw [E]
def move(x:Vec)(A:Mat6):Mat6:=(rotScale x)⁻¹ • (rot x*A*rotBack x)
theorem move_one(x:Vec)(h:inner x x=1)(hx:1+x 0≠0):move x 1=1:=by
 have H:rotScale x≠0:=by unfold rotScale;exact mul_ne_zero (by norm_num) hx
 rw [move,mul_one,(rot_inverse x h).1,smul_smul,inv_mul_cancel₀ H,one_smul]
theorem move_mul(x:Vec)(A B:Mat6)(h:inner x x=1)(hx:1+x 0≠0):
 move x A*move x B=move x (A*B):=by
 have H:rotScale x≠0:=by unfold rotScale;exact mul_ne_zero (by norm_num) hx
 unfold move
 rw [smul_mul_assoc,mul_smul_comm,smul_smul]
 have E:(rot x*A*rotBack x)*(rot x*B*rotBack x)=
   rot x*A*(rotBack x*rot x)*B*rotBack x:=by noncomm_ring
 rw [E,(rot_inverse x h).2,mul_smul_comm,mul_one,smul_mul_assoc,smul_mul_assoc,smul_smul]
 rw [show (rotScale x)⁻¹*(rotScale x)⁻¹*rotScale x=(rotScale x)⁻¹ by rw [mul_assoc,inv_mul_cancel₀ H,mul_one]]
 rw [mul_assoc (rot x) A B]
theorem move_normal(x:Vec)(h:inner x x=1)(hx:1+x 0≠0):
 move x nslash=slash x:=by
 have H:rotScale x≠0:=by unfold rotScale;exact mul_ne_zero (by norm_num) hx
 rw [move,rot_normal x h,mul_assoc,(rot_inverse x h).1,mul_smul_comm,mul_one,smul_smul,inv_mul_cancel₀ H,one_smul]
theorem move_tangent(x:Vec)(i:Fin 5)(h:inner x x=1)(hx:1+x 0≠0):
 move x (γ i.succ)=slash (movingFrame x i):=by
 have H:rotScale x≠0:=by unfold rotScale;exact mul_ne_zero (by norm_num) hx
 rw [move,rot_tangent x i h hx,mul_assoc,(rot_inverse x h).1,mul_smul_comm,mul_one,smul_smul,inv_mul_cancel₀ H,one_smul]
theorem move_intrinsic(x:Vec)(i:Fin 5)(h:inner x x=1)(hx:1+x 0≠0):
 move x (c nvec (axis i.succ))=c x (movingFrame x i):=by
 rw [c,slash_axis,←show nslash=slash nvec from rfl,←move_mul x _ _ h hx,move_normal x h hx,move_tangent x i h hx,c]
#print axioms rot_inverse
#print axioms rot_tangent
#print axioms move_intrinsic
end AdS5CFT4.SUSY.SphereSpin
