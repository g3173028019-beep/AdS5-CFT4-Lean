import AdS5CFT4.SUSY.TwistSpatialEta
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
/-! Genuine whole integer KK spectral asymmetry with arbitrary Wilson-line
root shift. Reindex all modes, rather than applying a Bernoulli polynomial
to an invalid unwrapped shift. The regulator is exactly |n+a| with genuine
zero mass omitted. Discontinuous changes occur only at an actual zero. -/
noncomputable section
open Real Filter Topology
namespace AdS5CFT4.SUSY.SpatialTwist
def signMass(x:ℝ):ℝ:=if 0<x then 1 else if x<0 then -1 else 0
def etaTerm(a ε:ℝ)(n:ℤ):ℝ:=
 signMass ((n:ℝ)+a)*exp (-ε*|(n:ℝ)+a|)
def etaInt(a ε:ℝ):ℝ:=∑'n:ℤ,etaTerm a ε n
lemma eta_plus{a ε:ℝ}(ha:0<a)(n:ℕ):
 etaTerm a ε (n:ℤ)=plusTail a ε n:=by
 have H:0<(n:ℝ)+a:=by positivity
 simp [etaTerm,signMass,H,abs_of_pos H,plusTail]
lemma eta_minus{a ε:ℝ}(ha:a<1)(n:ℕ):
 etaTerm a ε (-((n:ℤ)+1))= -minusTail a ε n:=by
 have H:-(n:ℝ)-1+a<0:=by linarith [show 0≤(n:ℝ) by positivity]
 unfold etaTerm signMass minusTail
 push_cast
 rw [show -(↑n+1:ℝ)+a=-(n:ℝ)-1+a by ring]
 simp [not_lt.mpr H.le,H,abs_of_neg H]
 congr 1
 ring <;>simp
lemma eta_summable{a ε:ℝ}(h:0<ε)(ha:0<a)(hA:a<1):
 Summable (etaTerm a ε):=by
 apply Summable.of_nat_of_neg_add_one
 · simp_rw [eta_plus ha,plus_factor]
   exact (summable_geometric_of_abs_lt_one (geom_exp ε h)).mul_left _
 · simp_rw [eta_minus hA,minus_factor]
   exact ((summable_geometric_of_abs_lt_one (geom_exp ε h)).mul_left _).neg
theorem eta_read{a ε:ℝ}(h:0<ε)(ha:0<a)(hA:a<1):
 etaInt a ε=etaReg a ε:=by
 unfold etaInt etaReg
 rw [←tsum_nat_add_neg_add_one (eta_summable h ha hA)]
 simp_rw [eta_plus ha,eta_minus hA,sub_eq_add_neg]
theorem integer_reindex(a ε:ℝ)(k:ℤ):
 etaInt (a+(k:ℝ)) ε=etaInt a ε:=by
 unfold etaInt
 rw [←(Equiv.addRight k).tsum_eq (etaTerm a ε)]
 congr 1
 ext n
 unfold etaTerm
 change _=signMass (((n+k:ℤ):ℝ)+a)*exp (-ε*|((n+k:ℤ):ℝ)+a|)
 push_cast
 rw [show (n:ℝ)+(a+(k:ℝ))=(n:ℝ)+(k:ℝ)+a by ring]
lemma etaTerm_odd(a ε:ℝ)(n:ℤ):etaTerm (-a) ε (-n)= -etaTerm a ε n:=by
 unfold etaTerm
 push_cast
 rw [show -(n:ℝ)+ -a= -((n:ℝ)+a) by ring,abs_neg]
 have H:signMass (-((n:ℝ)+a))= -signMass ((n:ℝ)+a):=by
  generalize (n:ℝ)+a=x
  unfold signMass
  rcases lt_trichotomy x 0 with E|E|E
  · rw [if_pos (neg_pos.mpr E),if_neg (not_lt.mpr E.le),if_pos E]
    norm_num
  · simp [E]
  · rw [if_neg (not_lt.mpr (neg_lt_zero.mpr E).le),if_pos (neg_lt_zero.mpr E),if_pos E]
 rw [H,neg_mul]
theorem eta_odd(a ε:ℝ):etaInt (-a) ε= -etaInt a ε:=by
 unfold etaInt
 rw [←(Equiv.neg ℤ).tsum_eq (etaTerm (-a) ε)]
 simp_rw [Equiv.neg_apply,etaTerm_odd,tsum_neg]
theorem eta_zero(ε:ℝ):etaInt 0 ε=0:=by
 have H:=eta_odd 0 ε
 simp only [neg_zero] at H
 linarith
lemma eta_zero_positive(ε:ℝ)(n:ℕ):etaTerm 0 ε ((n:ℤ)+1)=exp (-ε*((n:ℝ)+1)):=by
 have H:0<(n:ℝ)+1:=by positivity
 simp [etaTerm,signMass,H,abs_of_pos H]
lemma eta_zero_summable{ε:ℝ}(h:0<ε):Summable (etaTerm 0 ε):=by
 have A:Summable (fun n:ℕ=>exp (-ε*((n:ℝ)+1))):=by
  have H:(fun n:ℕ=>exp (-ε*((n:ℝ)+1)))=fun n=>exp (-ε)*(exp (-ε))^n:=by
   ext n
   simpa [plusTail] using plus_factor 1 ε n
  rw [H]
  exact (summable_geometric_of_abs_lt_one (geom_exp ε h)).mul_left _
 apply Summable.of_nat_of_neg_add_one
 · apply (summable_nat_add_iff 1).mp
   simp_rw [Nat.cast_add,Nat.cast_one,eta_zero_positive]
   exact A
 · have E:(fun n:ℕ=> etaTerm 0 ε (-((n:ℤ)+1)))=fun n:ℕ=> -exp (-ε*((n:ℝ)+1)):=by
    ext n
    simpa [eta_zero_positive] using etaTerm_odd 0 ε ((n:ℤ)+1)
   rw [E]
   exact A.neg
theorem etaInt_limit{a:ℝ}(ha:0<a)(hA:a<1):
 Tendsto (etaInt a) (𝓝[>]0) (𝓝 (1-2*a)):=by
 apply (eta_limit a).congr'
 filter_upwards [self_mem_nhdsWithin] with ε hε
 exact (eta_read (show 0<ε from hε) ha hA).symm
/-- Opposite color roots for the three massive chiral adjoint towers.
The R shift is 2/3; the gauge holonomy shift d is dimensionless.
In each no-crossing chamber the regulated asymmetry has a constant
integer level jump when a new charged zero mode passes through. -/
def rootPair(d ε:ℝ):ℝ:=etaInt (2/3+d) ε+etaInt (2/3-d) ε
theorem pair_near_zero{d:ℝ}(h:0≤d)(H:d<1/3):
 Tendsto (rootPair d) (𝓝[>]0) (𝓝 (-2/3)):=by
 have A:=etaInt_limit (a:=2/3+d) (by linarith) (by linarith)
 have B:=etaInt_limit (a:=2/3-d) (by linarith) (by linarith)
 have S:=A.add B
 convert S using 1
 · rfl
 · ring
theorem pair_middle{d:ℝ}(h:1/3<d)(H:d<2/3):
 Tendsto (rootPair d) (𝓝[>]0) (𝓝 (4/3)):=by
 have A:=etaInt_limit (a:=d-1/3) (by linarith) (by linarith)
 have B:=etaInt_limit (a:=2/3-d) (by linarith) (by linarith)
 have S:=A.add B
 have T:1-2*(d-1/3)+(1-2*(2/3-d))=(4/3:ℝ):=by ring
 rw [T] at S
 apply S.congr'
 apply Filter.Eventually.of_forall
 intro ε
 unfold rootPair
 simp only [Pi.add_apply]
 rw [show 2/3+d=d-1/3+(1:ℤ) from by push_cast;ring,integer_reindex]
theorem pair_near_one{d:ℝ}(h:2/3<d)(H:d≤1):
 Tendsto (rootPair d) (𝓝[>]0) (𝓝 (-2/3)):=by
 have A:=etaInt_limit (a:=d-1/3) (by linarith) (by linarith)
 have B:=etaInt_limit (a:=5/3-d) (by linarith) (by linarith)
 have S:=A.add B
 have T:1-2*(d-1/3)+(1-2*(5/3-d))=(-2/3:ℝ):=by ring
 rw [T] at S
 apply S.congr'
 apply Filter.Eventually.of_forall
 intro ε
 unfold rootPair
 simp only [Pi.add_apply]
 rw [show 2/3+d=d-1/3+(1:ℤ) from by push_cast;ring,integer_reindex]
 rw [show 2/3-d=5/3-d+(-1:ℤ) from by push_cast;ring,integer_reindex]
/-- Gaugino and its opposite root shifts are paired exactly. -/
theorem gaugino_pair(d ε:ℝ):etaInt d ε+etaInt (-d) ε=0:=by
 rw [eta_odd,add_neg_cancel]
#print axioms eta_read
#print axioms integer_reindex
#print axioms eta_odd
#print axioms pair_near_zero
#print axioms pair_middle
#print axioms pair_near_one
end AdS5CFT4.SUSY.SpatialTwist
