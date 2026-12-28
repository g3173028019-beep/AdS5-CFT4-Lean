import AdS5CFT4.Perturbative.S4MirrorTransfer
import AdS5CFT4.Perturbative.QSCSpinFourRoots
/-! # Literal mirror denominator and removable apparent real poles.
For Q≥2 each shifted Baxter polynomial is nonzero on the real
integration axis by the independently proved four real roots.
At Q=1 the double P(q/2) factor cancels exactly. Fill this continuation,
as well as the apparent finite-summand poles at q=0, without equating
the totalized division at those points to the physical continuation. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.S4Mirror
open Complex Filter
open scoped Topology

def R(Q q:ℂ):ℂ:=P ((q-I*(Q-1))/2)*P ((q+I*(Q-1))/2)*
  P ((q+I*(Q+1))/2)*P ((q-I*(Q+1))/2)
/-- Without the common physical factor −64 g⁸ H₄², Eq.(17). -/
def rawKernel(Q:ℕ)(q:ℂ):ℂ:=16*T Q q^2/(D Q q^2*R Q q)
def rationalKernel(Q q:ℂ):ℂ:=16*Q^2*numFactor Q q^2/(D Q q^4*R Q q)
def oneKernel(q:ℂ):ℂ:=64/(D 1 q^4*P (q/2+I)*P (q/2-I))

theorem P_ne {u:ℂ}(H:u.im≠0):P u≠0:=by rw [P_measured];exact mul_ne_zero (by norm_num) (Q4_nonzero_of_im H)
theorem d_real_ne(Q j:ℕ){q:ℝ}(H:q≠0):d Q q j≠0:=by
  intro K
  have J:=congrArg Complex.im K
  simp [d,Complex.mul_im] at J
  exact H J

theorem D_real_ne {Q:ℕ}(H:0<Q)(q:ℝ):D Q q≠0:=by
  have K:0<q^2+(Q:ℝ)^2:=add_pos_of_nonneg_of_pos (sq_nonneg q) (sq_pos_of_pos (by exact_mod_cast H))
  unfold D
  exact_mod_cast K.ne'

theorem shifted_im (Q q:ℝ):( ((q:ℂ)+I*(Q-1))/2).im=(Q-1)/2∧
    (((q:ℂ)-I*(Q-1))/2).im= -(Q-1)/2∧
    (((q:ℂ)+I*(Q+1))/2).im=(Q+1)/2∧
    (((q:ℂ)-I*(Q+1))/2).im= -(Q+1)/2:=by
  norm_num [Complex.div_im,Complex.mul_im,Complex.add_im,Complex.sub_im] <;>ring

theorem R_real_ne {Q:ℕ}(H:1<Q)(q:ℝ):R Q q≠0:=by
  have A:1<(Q:ℝ):=by exact_mod_cast H
  obtain ⟨J1,J2,J3,J4⟩:=shifted_im (Q:ℝ) q
  have a:(((q:ℂ)-I*((Q:ℂ)-1))/2).im≠0:=by
    push_cast at J2
    rw [J2]
    linarith
  have b:(((q:ℂ)+I*((Q:ℂ)-1))/2).im≠0:=by
    push_cast at J1
    rw [J1]
    linarith
  have c:(((q:ℂ)+I*((Q:ℂ)+1))/2).im≠0:=by
    push_cast at J3
    rw [J3]
    linarith
  have d:(((q:ℂ)-I*((Q:ℂ)+1))/2).im≠0:=by
    push_cast at J4
    rw [J4]
    linarith
  unfold R
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (P_ne a) (P_ne b)) (P_ne c)) (P_ne d)

theorem raw_eq {Q:ℕ}{q:ℂ}(H:∀j≤Q,d Q q j≠0)(D0:D Q q≠0)(R0:R Q q≠0):
    rawKernel Q q=rationalKernel Q q:=by
  unfold rawKernel rationalKernel
  rw [T_closed Q q H,closedT]
  field_simp [D0,R0] <;>ring

theorem C_one(q:ℂ):numFactor 1 q= -2*P (q/2):=by unfold numFactor A D P;ring
theorem R_one(q:ℂ):R 1 q=P (q/2)^2*P (q/2+I)*P (q/2-I):=by
  unfold R
  simp
  rw [show (q+I*(1+1))/2=q/2+I by ring,show (q-I*(1+1))/2=q/2-I by ring]
  ring
theorem one_cancel {q:ℂ}(D0:D 1 q≠0)(A0:P (q/2)≠0)
    (P0:P (q/2+I)≠0)(M0:P (q/2-I)≠0):
    rationalKernel 1 q=oneKernel q:=by
  unfold rationalKernel oneKernel
  rw [C_one,R_one]
  field_simp [D0,A0,P0,M0] <;>ring

theorem one_plus_ne(q:ℝ):P ((q:ℂ)/2+I)≠0:=by
  apply P_ne
  norm_num [Complex.div_im,Complex.add_im]
theorem one_minus_ne(q:ℝ):P ((q:ℂ)/2-I)≠0:=by
  apply P_ne
  norm_num [Complex.div_im,Complex.sub_im]

theorem actual_regular_ge2 {Q:ℕ}(H:1<Q){q:ℝ}(N:q≠0):
    rawKernel Q q=rationalKernel Q q:=
  raw_eq (fun j _=>d_real_ne Q j N) (D_real_ne (by omega) q) (R_real_ne H q)
theorem actual_regular_one {q:ℝ}(N:q≠0)(A0:P ((q:ℂ)/2)≠0):
    rawKernel 1 q=oneKernel q:=by
  rw [raw_eq (fun j _=>d_real_ne 1 j N) (D_real_ne (by decide:0<1) q)
    (by change R (1:ℂ) q≠0;rw [R_one];exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 A0) (one_plus_ne q)) (one_minus_ne q))]
  exact one_cancel (D_real_ne (by decide:0<1) q) A0 (one_plus_ne q) (one_minus_ne q)

theorem rational_cont {Q:ℕ}(H:1<Q):Continuous (fun q:ℝ=>rationalKernel Q q):=by
  have N:Continuous (fun q:ℝ=>(16:ℂ)*(Q:ℂ)^2*numFactor Q q^2):=by unfold numFactor A D;fun_prop
  have F:Continuous (fun q:ℝ=>D Q q^4):=by unfold D;fun_prop
  have G:Continuous (fun q:ℝ=>R Q q):=by unfold R P;fun_prop
  exact N.div (F.mul G) (fun q=>mul_ne_zero (pow_ne_zero 4 (D_real_ne (by omega) q)) (R_real_ne H q))
theorem one_cont:Continuous (fun q:ℝ=>oneKernel q):=by
  have A:Continuous (fun q:ℝ=>D 1 q^4):=by unfold D;fun_prop
  have B:Continuous (fun q:ℝ=>P ((q:ℂ)/2+I)):=by unfold P;fun_prop
  have numFactor:Continuous (fun q:ℝ=>P ((q:ℂ)/2-I)):=by unfold P;fun_prop
  have F:Continuous (fun q:ℝ=>D 1 q^4*P ((q:ℂ)/2+I)*P ((q:ℂ)/2-I)):=(A.mul B).mul numFactor
  have G(q:ℝ):D 1 q^4*P ((q:ℂ)/2+I)*P ((q:ℂ)/2-I)≠0:=by
    have D1:D (1:ℂ) q≠0:=by exact D_real_ne (by decide:0<1) q
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero 4 D1) (one_plus_ne q)) (one_minus_ne q)
  have N:Continuous (fun _:ℝ=>(64:ℂ)):=continuous_const
  change Continuous (fun q:ℝ=>(64:ℂ)/(D 1 q^4*P ((q:ℂ)/2+I)*P ((q:ℂ)/2-I)))
  exact N.div F G

end AdS5CFT4.Perturbative.QSC.S4Mirror
#print axioms AdS5CFT4.Perturbative.QSC.S4Mirror.actual_regular_ge2
#print axioms AdS5CFT4.Perturbative.QSC.S4Mirror.actual_regular_one
#print axioms AdS5CFT4.Perturbative.QSC.S4Mirror.one_cont
