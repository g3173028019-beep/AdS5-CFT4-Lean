import AdS5CFT4.Perturbative.S4MirrorPoleCertificate
import AdS5CFT4.Perturbative.TwistTwoHarmonicTail
import AdS5CFT4.Perturbative.QSCSpinFourGaugeDictionary
/-! # Unconditional sum of the actual kinematic pole tower (S=4)
The moving quartic denominator terms are an exact first difference.
Prove absolute summability and the true finite boundary contribution.
The relation to the physical mirror *integral* still needs the
dynamical-pole cancellation and a justified contour closure; both
are distinguished from this unconditional kinematic tower. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.S4Mirror
open Real Complex Filter Finset
open scoped Topology

def Ar(q:ℝ):ℝ:=35*q^4-70*q^3+85*q^2-50*q+12
theorem Ar_shift(q:ℝ):Ar q=35*(q-1/2)^4+(65/2)*(q-1/2)^2+27/16:=by unfold Ar;ring
theorem Ar_pos(q:ℝ):0<Ar q:=by rw [Ar_shift];positivity
theorem Ar_ge {q:ℝ}(Q:1≤q):q^4≤Ar q:=by
  have H: (q/2)^4≤(q-1/2)^4:=pow_le_pow_left₀ (by positivity) (by linarith) _
  rw [Ar_shift]
  nlinarith [sq_nonneg (q-1/2)]

def term(q u v c:ℝ)(k:ℕ):ℝ:=c*(u*q^2-u*q+v)/(Ar q)^k
def Fr(q:ℝ):ℝ:=term q 560 113 (410/3) 4-term q 980 36587 (5/108) 2+
    term q 1610 263 (5/72) 1+term q 18270 7351 (5/3) 3

theorem F_cast(q:ℝ):F (q:ℂ)=(Fr q:ℂ):=by
  have A:Aminus (q:ℂ)=(Ar q:ℂ):=by unfold Aminus Ar;push_cast;ring
  unfold F Fnum Fr term
  rw [A]
  push_cast
  field_simp [show (Ar q:ℂ)≠0 by exact_mod_cast (Ar_pos q).ne'] <;>ring

theorem term_nonneg {q u v c:ℝ}(Q:1≤q)(U:0≤u)(V:0≤v)(C0:0≤c)(k:ℕ):
    0≤term q u v c k:=by
  unfold term
  apply div_nonneg (mul_nonneg C0 _) (pow_nonneg (Ar_pos q).le _)
  nlinarith [mul_nonneg U (mul_nonneg (show 0≤q by linarith) (sub_nonneg.mpr Q))]
theorem term_bound {q u v c:ℝ}(Q:1≤q)(U:0≤u)(V:0≤v)(C0:0≤c){k:ℕ}(K:0<k):
    term q u v c k≤c*(u+v)/q^2:=by
  have A:=Ar_ge Q
  have P:0<q:=by linarith
  have B:1≤q^4:=by simpa using pow_le_pow_left₀ (by norm_num:(0:ℝ)≤1) Q 4
  have A1:1≤Ar q:=B.trans A
  have T:q^4≤(Ar q)^k:=A.trans (by simpa only [pow_one] using pow_le_pow_right₀ A1 (Nat.succ_le_of_lt K))
  have N:u*q^2-u*q+v≤(u+v)*q^2:=by
    nlinarith [mul_nonneg U P.le,mul_nonneg V (show 0≤q^2-1 by nlinarith [mul_nonneg (sub_nonneg.mpr Q) (by positivity:0≤q+1)])]
  unfold term
  calc
    _≤c*((u+v)*q^2)/(Ar q)^k:=div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left N C0) (pow_nonneg (Ar_pos q).le _)
    _≤c*((u+v)*q^2)/q^4:=div_le_div_of_nonneg_left (by positivity) (by positivity) T
    _=_:=by field_simp [P.ne'] <;>ring

theorem term_summable (u v c:ℝ)(U:0≤u)(V:0≤v)(C0:0≤c)(k:ℕ)(K:0<k):
    Summable (fun n:ℕ=>term (TwistTwo.pos n) u v c k):=by
  have S:Summable (fun n:ℕ=>c*(u+v)/(TwistTwo.pos n)^2):=by
    simpa only [mul_one_div] using (TwistTwo.powers_summable (by decide:1<2)).mul_left (c*(u+v))
  have H(n:ℕ):1≤TwistTwo.pos n:=by unfold TwistTwo.pos;linarith [Nat.cast_nonneg (α:=ℝ) n]
  exact S.of_nonneg_of_le (fun n=>term_nonneg (H n) U V C0 k) (fun n=>term_bound (H n) U V C0 K)

theorem Fr_summable:Summable (fun n:ℕ=>Fr (TwistTwo.pos n)):=by
  exact (((term_summable 560 113 (410/3) (by norm_num) (by norm_num) (by norm_num) 4 (by decide)).sub
    (term_summable 980 36587 (5/108) (by norm_num) (by norm_num) (by norm_num) 2 (by decide))).add
    (term_summable 1610 263 (5/72) (by norm_num) (by norm_num) (by norm_num) 1 (by decide))).add
    (term_summable 18270 7351 (5/3) (by norm_num) (by norm_num) (by norm_num) 3 (by decide))

theorem Ffirst:Fr (TwistTwo.pos 0)= -8315/3456:=by norm_num [Fr,term,Ar,TwistTwo.pos]

/-- The coefficient in h=−i(q−iQ) of the actual principal part. -/
def centralReal(Q:ℝ):ℝ:=Fr (Q+1)-Fr Q+115/(18*Q^3)-10/Q^5
theorem central_cast {Q:ℝ}(H:0<Q):a3 (Q:ℂ)=(centralReal Q:ℂ):=by
  rw [physical_central_difference H]
  unfold centralReal
  rw [F_cast]
  have J:=F_cast (Q+1)
  push_cast at J
  rw [J]
  push_cast
  ring

theorem difference_sum:HasSum (fun n:ℕ=>Fr (TwistTwo.pos (n+1))-Fr (TwistTwo.pos n)) (8315/3456):=by
  let f:ℕ→ℝ:=fun n=>Fr (TwistTwo.pos n)
  have S:Summable f:=Fr_summable
  have H:=((summable_nat_add_iff 1).2 S).hasSum.sub S.hasSum
  have A:=S.tsum_eq_zero_add
  have B:(∑'n,f (n+1))-(∑'n,f n)=8315/3456:=by
    have E:f 0= -8315/3456:=Ffirst
    linarith
  rw [B] at H
  exact H

theorem zeta_sum {p:ℕ}(P:1<p):HasSum (fun n:ℕ=>1/(TwistTwo.pos n)^p) (TwistTwo.Z p):=
  (TwistTwo.powers_summable P).hasSum
def centralTotal:ℝ:=8315/3456+(115/18)*TwistTwo.Z 3-10*TwistTwo.Z 5

theorem actual_central_sum:HasSum (fun n:ℕ=>centralReal (TwistTwo.pos n)) centralTotal:=by
  have H:=(difference_sum.add ((zeta_sum (by decide:1<3)).mul_left (115/18:ℝ))).sub
    ((zeta_sum (by decide:1<5)).mul_left (10:ℝ))
  convert H using 1
  · funext n
    have E:TwistTwo.pos (n+1)=TwistTwo.pos n+1:=by unfold TwistTwo.pos;push_cast;ring
    simp only [centralReal,E,Pi.add_apply,Pi.sub_apply,Pi.mul_apply]
    ring
  · rfl

/-- With the physical −64g⁸ H₄² multiplier and i times the q-plane
residue i a₃, the kinematic correction has positive 64 H₄² times
the h-coefficient. This is the literal summed physical kinematic
piece, not the proof of all other mirror pole cancellations. -/
def kinWrap:ℝ:=5196875/7776+143750/81*TwistTwo.Z 3-25000/9*TwistTwo.Z 5
theorem physical_kin_sum:HasSum (fun n:ℕ=>64*(TwistTwo.H 4)^2*centralReal (TwistTwo.pos n)) kinWrap:=by
  have H:=actual_central_sum.mul_left (64*(TwistTwo.H 4)^2)
  have E:64*(TwistTwo.H 4)^2*centralTotal=kinWrap:=by rw [gauge_H4];unfold centralTotal kinWrap;ring
  rw [E] at H
  exact H

end AdS5CFT4.Perturbative.QSC.S4Mirror
#print axioms AdS5CFT4.Perturbative.QSC.S4Mirror.central_cast
#print axioms AdS5CFT4.Perturbative.QSC.S4Mirror.actual_central_sum
#print axioms AdS5CFT4.Perturbative.QSC.S4Mirror.physical_kin_sum
