import AdS5CFT4.Protected.ExtremalTwoFermion
import AdS5CFT4.Protected.BMNFallingWindow

/-! # All four factorial packets in the measured external normalization
Separate the exact numerator and each exact finite-rank norm from their
respective planar estimates. Their ratio, not the unnormalized overlap,
is the observable to be compared with the planar supergravity coupling. -/
noncomputable section
namespace AdS5CFT4.Protected.ExtremeTrace.BMN
open Real Filter TraceSplit Fermion
open scoped Topology
def normFactor(N J:ℕ):ℝ:=sigma N J/((J:ℝ)*(N:ℝ)^J)
def bareFactor(N q r:ℕ):ℝ:=(three N q r).re/(((q:ℝ)*r*(q+r))*(N:ℝ)^(q+r-1))
def unitFactor(N q r:ℕ):ℝ:=(N:ℝ)*measuredUnit N q r/sqrt ((q:ℝ)*r*(q+r))
def jumps(N J q r:ℕ):ℝ:=ladder N J J-ladder N J r-ladder N J q+ladder N J 0
def rise(J N:ℕ):ℝ:=((J:ℝ)+1)/(J:ℝ)
def chi(J N:ℕ):ℝ:=(J:ℝ)^2/N
def part(b J:ℕ):ℝ:=(b:ℝ)/J
lemma raw_two_real (N J:ℕ)(hp:0<J):sigma N J=(((J+N).descFactorial (J+1):ℝ)-N.descFactorial (J+1))/(J+1):=by
 rw [sigma,exact_two N _ hp]
 unfold exactNorm fall
 rw [show ((J+1:ℕ):ℂ)=((J:ℝ)+1:ℝ) by push_cast;rfl,Complex.div_ofReal_re]
 simp
lemma raw_three_real(N q r:ℕ)(hq:0<q)(hr:0<r): (three N q r).re=
 (((q+r+N).descFactorial (q+r+1):ℝ)-(r+N).descFactorial (q+r+1)-(q+N).descFactorial (q+r+1)+N.descFactorial (q+r+1))/(q+r+1):=by
 rw [finite_all N q r hq hr];unfold exactColor fall;dsimp only
 rw [show ((q+r+1:ℕ):ℂ)=((q:ℝ)+r+1:ℝ) by push_cast;rfl,Complex.div_ofReal_re];simp
lemma two_packets {N J:ℕ}(hn:0<N)(hj:0<J):
 normFactor N J=(ladder N J J-ladder N J 0)/(rise J N*chi J N):=by
 rw [normFactor,raw_two_real N _ hj]
 unfold ladder rise chi;simp only [add_zero,add_comm N J,pow_succ]
 have n:(N:ℝ)≠0:=by exact_mod_cast hn.ne'
 have j:(J:ℝ)≠0:=by exact_mod_cast hj.ne'
 field_simp [n,j] <;> ring
lemma four_packets {N q r:ℕ}(hn:0<N)(hq:0<q)(hr:0<r):
 bareFactor N q r=jumps N (q+r) q r/
  (rise (q+r) N*(chi (q+r) N)^2*part q (q+r)*part r (q+r)):=by
 rw [bareFactor,raw_three_real N _ _ hq hr]
 unfold jumps ladder rise chi part
 simp only [add_zero,add_comm N q,add_comm N r,add_comm N (q+r),Nat.cast_add]
 have n:(N:ℝ)≠0:=by exact_mod_cast hn.ne'
 have a:0<(q:ℝ):=by exact_mod_cast hq
 have b:0<(r:ℝ):=by exact_mod_cast hr
 have e:(N:ℝ)^(q+r+1)=(N:ℝ)^(q+r-1)*(N:ℝ)^2:=by rw [←pow_add];congr 1;omega
 rw [e];field_simp [n,a.ne',b.ne',(add_pos a b).ne'] <;> ring
theorem unit_packets {N q r:ℕ}(hn:0<N)(hq:0<q)(hr:0<r):
 unitFactor N q r=bareFactor N q r/sqrt (normFactor N q*normFactor N r*normFactor N (q+r)):=by
 have n:0<(N:ℝ):=by exact_mod_cast hn
 have a:0<(q:ℝ):=by exact_mod_cast hq
 have b:0<(r:ℝ):=by exact_mod_cast hr
 have g:=positive_gram hn q r
 let v:ℝ:=(q:ℝ)*r*(q+r)
 have hp:0<v:=by unfold v;positivity
 have e:normFactor N q*normFactor N r*normFactor N (q+r)=gram3 N q r/(v*((N:ℝ)^(q+r))^2):=by
   unfold v normFactor gram3;push_cast;rw [pow_add];field_simp [n.ne',a.ne',b.ne',(add_pos a b).ne'] <;> ring
 rw [e,Real.sqrt_div g.le,Real.sqrt_mul hp.le,Real.sqrt_sq (by positivity)]
 unfold unitFactor measuredUnit bareFactor
 change (N:ℝ)*((three N q r).re/sqrt (gram3 N q r))/sqrt v=
   (three N q r).re/(v*(N:ℝ)^(q+r-1))/(sqrt (gram3 N q r)/(sqrt v*(N:ℝ)^(q+r)))
 have e':(N:ℝ)^(q+r)=(N:ℝ)*(N:ℝ)^(q+r-1):=by conv_lhs=>rw [show q+r=q+r-1+1 by omega,pow_succ']
 rw [e'];field_simp [n.ne',hp.ne',(sqrt_pos.mpr hp).ne',(sqrt_pos.mpr g).ne']
 rw [sq_sqrt hp.le] <;> ring
end AdS5CFT4.Protected.ExtremeTrace.BMN
#print axioms AdS5CFT4.Protected.ExtremeTrace.BMN.unit_packets
