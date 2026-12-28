import AdS5CFT4.Protected.HiddenTen3333SpinTower
import AdS5CFT4.SUSY.TwistSixPositiveCut
noncomputable section
namespace AdS5CFT4.Protected.StrongMixedSixLoop
open Real Finset MeasureTheory
open AdS5CFT4.SUSY.MixedSix AdS5CFT4.SUSY.MixedRow AdS5CFT4.SUSY.MixedCut AdS5CFT4.SUSY.TwistFour
open scoped Classical
lemma common_eq(l:ℕ):AdS5CFT4.Protected.HiddenTen.ThreeSpin.common l=AdS5CFT4.SUSY.MixedRow.common l:=rfl
lemma measured_third(l:ℕ):36*AdS5CFT4.Protected.HiddenTen.ThreeSpin.unitWeight l=common l*m33 l:=by
 rw [AdS5CFT4.Protected.HiddenTen.ThreeSpin.actual_m33,common_eq];rfl
lemma actual_base_telescope:AdS5CFT4.Protected.HiddenTen.ThreeSpin.BaseTelescope:=by
 intro n
 have W(i:ℕ):AdS5CFT4.Protected.HiddenTen.ThreeSpin.Brow n i=(9/10:ℝ)*band 1 n i:=by
  by_cases h:2*i≤n
  · unfold AdS5CFT4.Protected.HiddenTen.ThreeSpin.Brow AdS5CFT4.Protected.HiddenTen.ThreeSpin.colCoeff band
    rw [if_pos h,if_pos h,←col_entry,head_common,←common_eq]
    push_cast;ring
  · simp [AdS5CFT4.Protected.HiddenTen.ThreeSpin.Brow,AdS5CFT4.Protected.HiddenTen.ThreeSpin.colCoeff,band,h]
 calc _=(9/10:ℝ)*(∑i∈range (n+1),band 1 n i):=by rw [mul_sum];exact sum_congr rfl (fun i _=>W i)
      _=_:=by rw [sum_band,←coefficient];unfold AdS5CFT4.Protected.HiddenTen.ThreeSpin.base23 AdS5CFT4.Protected.HiddenTen.ThreeRow.unequalCoef betaCoef;ring
/-- This binds actual 3333 row to the old measured common 2233
finite-color stripped normalization, not to published m33 alone. -/
theorem actual_33_tree{z:ℝ}(h:0≤z)(p:z<1):HasSum (fun i:ℕ=>AdS5CFT4.Protected.HiddenTen.ThreeSpin.unitWeight (2*i)*AdS5CFT4.Protected.HiddenTen.ThreeSpin.block (2*i) z) (AdS5CFT4.Protected.HiddenTen.ThreeRow.fullFirst (1-z)).re:=
 AdS5CFT4.Protected.HiddenTen.ThreeSpin.actual_all_spin_3333 actual_base_telescope h p

def q23(l:ℕ):ℝ:=m23*(m22/a2 l+m33 l/a3 l)
def q33(l:ℕ):ℝ:=m23^2/a2 l+(m33 l)^2/a3 l
lemma mixed_trace(l:ℕ):e₁ l+e₂ l=m22/a2 l+m33 l/a3 l:=by
 unfold e₁ e₂ m22 m33 a2 a3;field_simp;ring

theorem measured_q23{l:ℕ}(s:Projection l):s.u*s.p*s.x^2+s.v*s.q*s.y^2=q23 l:=by
 have W:s.u*s.p*s.x^2+s.v*s.q*s.y^2=m23*(s.x+s.y):=by
  linear_combination (s.x+s.y)*s.T23-s.x*s.y*s.orth
 rw [W,q23,←mixed_trace]
 rcases spectrum s with ⟨X,Y⟩|⟨X,Y⟩ <;>rw [X,Y] <;>ring

theorem measured_q33{l:ℕ}(s:Projection l):s.p^2*s.x^2+s.q^2*s.y^2=q33 l:=by
 have rel:s.u*s.p*(s.x-s.y)=m23:=by linear_combination s.T23-s.y*s.orth
 have det:(s.u*s.p)^2=(s.v*s.q)^2:=by linear_combination (s.u*s.p-s.v*s.q)*s.orth
 unfold q33
 field_simp [(p2 l).ne',(p3 l).ne']
 rw [←s.norm2,←s.norm3,←s.T33,←rel]
 linear_combination -s.p^2*(s.x-s.y)^2*det

def w23(l:ℕ):ℝ:=common l*q23 l/(32*6)
def w33(l:ℕ):ℝ:=common l*q33 l/(32*9)
lemma resolvent23(l:ℕ):w23 l=head (1+l)*(-189/E l+135/Hh l):=by
 rw [w23,head_common];unfold q23 m23 m22 m33 a2 a3 E Hh;field_simp;ring
lemma resolvent33(l:ℕ):w33 l=head (1+l)*(9/4+567/E l-(675/2)/Hh l):=by
 rw [w33,head_common];unfold q33 m23 m33 a2 a3 E Hh;field_simp;ring

def baseTerm(z:ℝ)(i:ℕ):ℝ:=head (1+2*i)*block (2*i) z
def baseSum(z:ℝ):ℝ:=∑'i,baseTerm z i
lemma base_actual{z:ℝ}(h:0≤z)(p:z<1):Summable (baseTerm z)∧HasSum (fun n=>z^n*carry 1 n) (baseSum z):=by
 have T:HasSum (fun n=>z^n*carry 1 n) (40*∫x,integrand z x):=by
  apply ((integrated_series h p).mul_left 40).congr_fun;intro n;rw [←coefficient];ring
 have S:HasSum (baseTerm z) (40*∫x,integrand z x):=full_tower 1 h p T
 refine ⟨S.summable,?_⟩;unfold baseSum;rw [S.tsum_eq];exact T

def part23(z:ℝ)(i:ℕ):ℝ:=w23 (2*i)*block (2*i) z
def part33(z:ℝ)(i:ℕ):ℝ:=w33 (2*i)*block (2*i) z
def sum23(z:ℝ):ℝ:=∑'i,part23 z i
def sum33(z:ℝ):ℝ:=∑'i,part33 z i
def cf23(n:ℕ):ℝ:= -189*tE n+135*tH n
def cf33(n:ℕ):ℝ:=9/4*carry 1 n+567*tE n-(675/2)*tH n

theorem actual_two_three{z:ℝ}(h:0≤z)(p:z<1):Summable (part23 z)∧HasSum (fun n=>z^n*cf23 n) (sum23 z):=by
 have A:=resolvent_sum true h p;have B:=resolvent_sum false h p
 have W(i:ℕ):part23 z i= -189*col true z i+135*col false z i:=by
  unfold part23 col;rw [resolvent23];simp [d];ring
 have J:=((A.1.hasSum.mul_left (-189)).add (B.1.hasSum.mul_left 135)).congr_fun W
 refine ⟨J.summable,?_⟩;unfold sum23;rw [J.tsum_eq]
 apply ((A.2.mul_left (-189)).add (B.2.mul_left 135)).congr_fun;intro n;simp [cf23,explicit];ring

theorem actual_three_three{z:ℝ}(h:0≤z)(p:z<1):Summable (part33 z)∧HasSum (fun n=>z^n*cf33 n) (sum33 z):=by
 have A:=resolvent_sum true h p;have B:=resolvent_sum false h p;have T:=base_actual h p
 have W(i:ℕ):part33 z i=9/4*baseTerm z i+567*col true z i-(675/2)*col false z i:=by
  unfold part33 col baseTerm;rw [resolvent33];simp [d];ring
 have J:=(((T.1.hasSum.mul_left (9/4)).add (A.1.hasSum.mul_left 567)).sub (B.1.hasSum.mul_left (675/2))).congr_fun W
 refine ⟨J.summable,?_⟩;unfold sum33;rw [J.tsum_eq]
 apply (((T.2.mul_left (9/4)).add (A.2.mul_left 567)).sub (B.2.mul_left (675/2))).congr_fun;intro n;simp [cf33,explicit];ring
#print axioms actual_base_telescope
#print axioms actual_33_tree
#print axioms measured_q23
#print axioms measured_q33
#print axioms actual_two_three
#print axioms actual_three_three
end AdS5CFT4.Protected.StrongMixedSixLoop
