import AdS5CFT4.SUSY.SchurJunctionTangent
/-! Genuine physical κ for any charge phase on the common spatial
plane. Precisely two nonparallel oriented charge phases yield the
same pair of algebraic conditions on a Majorana-Weyl seed,
Q₀ f=f and K f=i f. No independent complex counting of anti-linear
operators. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.IIBSpin

lemma junction_x_square:gLower 1*gLower 1=1:=by
 rw [lower_diag];norm_num [η]
lemma junction_x_radial:gLower 1*rGamma= -(rGamma*gLower 1):=lower_anticomm 1 (by decide)
lemma junction_x_time:gLower 1*gLower 0= -(gLower 0*gLower 1):=by
 have H:=lower_cliff 1 0
 simp at H
 exact eq_neg_of_add_eq_zero_left H

theorem junction_K_square:junctionK*junctionK= -(1:M16):=by
 unfold junctionK
 rw [aK_mul,show (rGamma*gLower 1)*(rGamma*gLower 1)=rGamma*(gLower 1*rGamma)*gLower 1 by noncomm_ring,
  junction_x_radial,mul_neg,neg_mul,show rGamma*(rGamma*gLower 1)*gLower 1=
       (rGamma*rGamma)*(gLower 1*gLower 1) by noncomm_ring,
  r_square,junction_x_square,one_mul,aK_neg_F1,aK_one]
lemma junction_KJ:junctionK*f1J= -junctionJ1:=by
 unfold junctionK f1J junctionJ1
 rw [aK_mul]
 have H:rGamma*gLower 0= -(gLower 0*rGamma):=by rw [lower_anticomm 0 (by decide),neg_neg]
 rw [show (rGamma*gLower 1)*(gLower 0*rGamma)=rGamma*(gLower 1*gLower 0)*rGamma by noncomm_ring,
     junction_x_time,mul_neg,neg_mul,
     show rGamma*(gLower 0*gLower 1)*rGamma=(rGamma*gLower 0)*(gLower 1*rGamma) by noncomm_ring,
     H,junction_x_radial,neg_mul,mul_neg,neg_neg,
     show (gLower 0*rGamma)*(rGamma*gLower 1)=gLower 0*(rGamma*rGamma)*gLower 1 by noncomm_ring,
     r_square,mul_one,aK_neg_F1]
lemma junction_JK:f1J*junctionK=junctionJ1:=by
 unfold f1J junctionK junctionJ1
 rw [aK_mul,show (gLower 0*rGamma)*(rGamma*gLower 1)=gLower 0*(rGamma*rGamma)*gLower 1 by noncomm_ring,
  r_square,mul_one]
lemma junction_K_real(v:V16):
 majorana16 (junctionK *ᵥ v)=junctionK *ᵥ majorana16 v:=by
 unfold junctionK
 rw [←aK_mul,←Matrix.mulVec_mulVec,←lower_radial,majorana_chiral_lower_anti,
   majorana_chiral_lower_anti,Matrix.mulVec_neg,neg_neg,lower_radial,Matrix.mulVec_mulVec,aK_mul]
theorem junction_QK_anti(v:V16):f1Q (junctionK *ᵥ v)= -(junctionK *ᵥ f1Q v):=by
 unfold f1Q
 rw [junction_K_real,Matrix.mulVec_mulVec,junction_JK,Matrix.mulVec_mulVec,junction_KJ,
  Matrix.neg_mulVec,neg_neg]
lemma junction_RK_anti:aK rGamma*junctionK= -(junctionK*aK rGamma):=by
 unfold junctionK
 rw [aK_mul,aK_mul,←mul_assoc,r_square,one_mul,mul_assoc,junction_x_radial,mul_neg,
   ←mul_assoc,r_square,one_mul,aK_neg_F1,neg_neg]

lemma junction_J1_action(v:V16):junctionJ1 *ᵥ majorana16 v= -(junctionK *ᵥ f1Q v):=by
 unfold f1Q
 rw [Matrix.mulVec_mulVec,junction_KJ,Matrix.neg_mulVec,neg_neg]
lemma phase_re_im(c:ℂ):((c.re:ℂ)-Complex.I*(c.im:ℂ))=star c:=by
 apply Complex.ext <;>simp [Complex.mul_re,Complex.mul_im]
lemma phase_sub_identity(c:ℂ)(hc:‖c‖=1):
 c*(c.re:ℂ)=1+Complex.I*(c*(c.im:ℂ)):=by
 have H:=phase_unit c hc
 rw [←phase_re_im] at H
 linear_combination H

/-- In the actual projection, the mismatch between angle and
charge disappears precisely on the selected eigenspace. -/
theorem junction_factor(c:ℂ)(hc:‖c‖=1)(v:V16):
 junctionQ c v=f1Q v+(c*(c.im:ℂ)) • (Complex.I • f1Q v-junctionK *ᵥ f1Q v):=by
 rw [junctionQ,junction_J1_action]
 change c • ((c.re:ℂ) • f1Q v+(c.im:ℂ) • (-(junctionK *ᵥ f1Q v)))=_
 rw [smul_add,smul_smul,smul_smul,phase_sub_identity c hc,add_smul,one_smul]
 module
lemma phase_square_identity(c:ℂ)(hc:‖c‖=1):
 c^2=1+2*Complex.I*(c*(c.im:ℂ)):=by
 have H:=phase_sub_identity c hc
 have C:c=(c.re:ℂ)+Complex.I*(c.im:ℂ):=by
  apply Complex.ext <;>simp [Complex.mul_re,Complex.mul_im]
 calc
  _=c*c:=pow_two c
  _=c*((c.re:ℂ)+Complex.I*(c.im:ℂ)):=congrArg (fun z:ℂ=>c*z) C
  _=_:=by linear_combination H
lemma distinct_phase_coeff(c d:ℂ)(hc:‖c‖=1)(hd:‖d‖=1)(h:c^2≠d^2):
 c*(c.im:ℂ)≠d*(d.im:ℂ):=by
 intro E
 exact h (by rw [phase_square_identity c hc,phase_square_identity d hd,E])

theorem junction_common(c:ℂ)(hc:‖c‖=1)(v:V16)
 (hQ:f1Q v=v)(hK:junctionK *ᵥ v=Complex.I • v):junctionQ c v=v:=by
 rw [junction_factor c hc,hQ,hK,sub_self,smul_zero,add_zero]
theorem junction_two_exact(c d:ℂ)(hc:‖c‖=1)(hd:‖d‖=1)
 (hn:c^2≠d^2)(v:V16):
 (junctionQ c v=v ∧ junctionQ d v=v) ↔
 (f1Q v=v ∧ junctionK *ᵥ v=Complex.I • v):=by
 constructor
 · rintro ⟨Hc,Hd⟩
   rw [junction_factor c hc] at Hc
   rw [junction_factor d hd] at Hd
   let w:=Complex.I • f1Q v-junctionK *ᵥ f1Q v
   have E:(c*(c.im:ℂ)-d*(d.im:ℂ)) • w=0:=by
    rw [sub_smul,sub_eq_zero]
    apply add_left_cancel (a:=f1Q v)
    exact Hc.trans Hd.symm
   have W:w=0:=(smul_eq_zero.mp E).resolve_left (sub_ne_zero.mpr (distinct_phase_coeff c d hc hd hn))
   change f1Q v+(c*(c.im:ℂ)) • w=v at Hc
   rw [W,smul_zero,add_zero] at Hc
   rw [show w=Complex.I • f1Q v-junctionK *ᵥ f1Q v from rfl,Hc,sub_eq_zero] at W
   exact ⟨Hc,W.symm⟩
 · rintro ⟨hQ,hK⟩
   exact ⟨junction_common c hc v hQ hK,junction_common d hd v hQ hK⟩
#print axioms junction_K_square
#print axioms junction_factor
#print axioms junction_two_exact
end AdS5CFT4.SUSY.IIBSpin
