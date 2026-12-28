import AdS5CFT4.Perturbative.KonishiMirrorPeriod

/-! # Discrete residue cancellation across the infinite mirror tower

A first difference leaves only the two genuine zeta moments. All identities
below are polynomial certificates in the arbitrary charge, with the
Q=1 boundary evaluated using its removable continuation, not a fitted sum. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Konishi
set_option linter.unusedSimpArgs false

def ub (q : ℝ) :=dm (-q)^4*(-17496*q*(18*q^5+36*q^4+6*q^3-18*q^2-9*q-1))
def bb (q : ℝ) :=dm (-q)^4*(-5832*q^2*(3*q^2+9*q+4)*(18*q^4+18*q^3-24*q^2-30*q-7))
def G (q : ℝ) :=(ub q*f0 (q+1)+3*bb q)/(36*f0 (q+1))
def AH (q : ℝ) :=1296*q/f0 q
def numB (d : ℝ) :=2592*d^3-6480*d^2+3888*d-648
def BH (d : ℝ) :=numB d/d^4
def K (q : ℝ) :=AH q-AH (q-1)+BH (dm (-q))

theorem f0_pos (q : ℝ) : 0<f0 q:=by unfold f0;positivity
theorem pair_reduced (q : ℝ) (H : q+1≠0) : pairVal q (q+1)=G q:=by
  have A : u q=(q+1)*ub q:=by unfold u ub;ring
  have B : b q=(q+1)*bb q:=by unfold b bb;ring
  have F : 1/3+(q+1)^2=f0 (q+1)/3:=by unfold f0;ring
  unfold pairVal G;rw [A,B,F];field_simp [H,(f0_pos (q+1)).ne'] <;> ring

theorem reduced {q : ℝ} (H : 1≤q) :
    value q=(coreVal q+G q-G (-q))/scaleD q:=by
  unfold value;rw [pair_reduced q (by linarith)]
  suffices A : pairVal (-q) (q-1)= -G (-q) by rw [A];ring
  rcases H.eq_or_lt with E|E
  · subst q;norm_num [pairVal,G,u,b,ub,bb,dm,f0]
  · rw [←pair_reduced (-q) (by linarith)]
    unfold pairVal;rw [show q-1=-(-q+1) by ring];rw [neg_sq,mul_neg,div_neg]

/- The common denominator is 288 q⁷ F₊ F₋ scaleD(q).
Multiply through before expanding, so the verification is one univariate
polynomial calculation rather than numerical interpolation. -/
set_option maxHeartbeats 1600000 in
theorem charge_poly (q : ℝ) :
    f0 (q+1)*f0 (q-1)*(144*c1 q*q^6+72*c2 q*q^4+54*c3 q*q^2+45*c4 q)+
    8*q^7*((ub q*f0 (q+1)+3*bb q)*f0 (q-1)-
            (ub (-q)*f0 (q-1)+3*bb (-q))*f0 (q+1)) =
    288*q^7*(1296*(q+1)*f0 (q-1)*scaleD q+1296*(q-1)*f0 (q+1)*scaleD q-
            2592*q*f0 (q+1)*f0 (q-1)*(dm q)^4*(dm (-q))^4+
            f0 (q+1)*f0 (q-1)*f0 q*(numB (dm q)*dm (-q)^4-numB (dm (-q))*dm q^4))+
    288*(864*q^4-1440*q^2)*f0 (q+1)*f0 (q-1)*scaleD q:=by
  unfold scaleD c1 c2 c3 c4 ub bb f0 W numB dm;ring

theorem charge_step {q : ℝ} (H : 1≤q) :
    value q=K (q+1)-K q+864/q^3-1440/q^5:=by
  have Q : q≠0:=by linarith
  have F : f0 (-q+1)=f0 (q-1):=by unfold f0;ring
  have M : dm (-(q+1))=dm q:=by unfold dm;ring
  rw [reduced H];unfold coreVal G K AH BH;rw [F,M,add_sub_cancel_right]
  have U : scaleD q=f0 q*dm q^4*dm (-q)^4:=by unfold scaleD W;ring
  let m:=288*q^7*f0 (q+1)*f0 (q-1)*scaleD q
  have h : m≠0:=by dsimp [m];exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ Q)) (f0_pos _).ne') (f0_pos _).ne') (scale_pos _).ne'
  apply mul_left_cancel₀ h
  calc
    _ = f0 (q+1)*f0 (q-1)*(144*c1 q*q^6+72*c2 q*q^4+54*c3 q*q^2+45*c4 q)+
       8*q^7*((ub q*f0 (q+1)+3*bb q)*f0 (q-1)-(ub (-q)*f0 (q-1)+3*bb (-q))*f0 (q+1)) :=by
         dsimp [m];field_simp [Q,(f0_pos (q+1)).ne',(f0_pos (q-1)).ne',(scale_pos q).ne'];ring
    _ = _ :=charge_poly q
    _ = _ :=by
      dsimp [m];rw [U];field_simp [Q,(f0_pos (q+1)).ne',(f0_pos (q-1)).ne',(f0_pos q).ne',(always_pos q).ne',(always_pos (-q)).ne'];ring

end AdS5CFT4.Perturbative.Konishi
#print axioms AdS5CFT4.Perturbative.Konishi.charge_step
