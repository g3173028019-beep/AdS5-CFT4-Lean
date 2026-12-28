import AdS5CFT4.Localization.UnequalDefectRodrigues
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
/-! Measured spin coefficient of the actual folded propagator
(1−2r cos θ+r²)^(-1). Repeated integration by parts computes it
as a strictly positive compact integral, uniformly for all spin. -/
noncomputable section
open Real Set MeasureTheory
namespace AdS5CFT4.Localization.UnequalDefect

def angularD (r x:ℝ):ℝ:=(1+r)^2-4*r*x
lemma angularD_lower {r x:ℝ}(R:0≤r)(X:x≤1): (1-r)^2≤angularD r x:=by
  unfold angularD
  nlinarith [mul_nonneg R (sub_nonneg.mpr X)]
lemma angularD_pos {r x:ℝ}(R:0≤r)(H:r<1)(X:x≤1):0<angularD r x:=
  (sq_pos_of_pos (sub_pos.mpr H)).trans_le (angularD_lower R X)
lemma angularD_chart (r x:ℝ): angularD r x=1-2*r*(2*x-1)+r^2:=by
  unfold angularD;ring

def kj (r:ℝ)(j:ℕ)(x:ℝ):ℝ:= (4*r)^j*(j.factorial:ℝ)/(angularD r x)^(j+1)

lemma kj_contOn {r:ℝ}(R:0≤r)(H:r<1)(n:ℕ):ContinuousOn (kj r n) (Icc 0 1):=by
  unfold kj
  have C:Continuous (angularD r):=continuous_const.sub (continuous_id.const_mul _)
  have N:ContinuousOn (fun _:ℝ ↦ (4*r)^n*(n.factorial:ℝ)) (Icc 0 1):=continuousOn_const
  have V:ContinuousOn (fun x:ℝ ↦ angularD r x^(n+1)) (Icc 0 1):=(C.pow (n+1)).continuousOn
  exact N.div V (fun x X=>pow_ne_zero _ (angularD_pos R H X.2).ne')
lemma kj_deriv {r x:ℝ}(R:0≤r)(H:r<1)(X:x≤1)(n:ℕ):
    HasDerivAt (kj r n) (kj r (n+1) x) x:=by
  have P:(angularD r x)≠0:=(angularD_pos R H X).ne'
  have D:HasDerivAt (angularD r) (-4*r) x:=by
    have A:HasDerivAt (fun t:ℝ ↦ t) 1 x:=hasDerivAt_id _
    convert (A.const_mul (4*r)).const_sub ((1+r)^2) using 1
    · rfl
    · ring
  have T:=((D.inv P).pow (n+1)).const_mul ((4*r)^n*(n.factorial:ℝ))
  convert T using 1
  · funext y;unfold kj;change (4*r)^n*(n.factorial:ℝ)/angularD r y^(n+1)=(4*r)^n*(n.factorial:ℝ)*(angularD r y)⁻¹^(n+1);rw [inv_pow,div_eq_mul_inv]
  · unfold kj
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,pow_succ (4*r)]
    have E:(angularD r x)⁻¹^n = ((angularD r x)^n)⁻¹:=inv_pow _ _
    simp only [Nat.cast_add,Nat.cast_one,add_tsub_cancel_right]
    simp only [Pi.inv_apply]
    rw [E,pow_succ (angularD r x) (n+1),pow_succ (angularD r x) n]
    field_simp [P,pow_ne_zero n P]
    <;> ring

def radialAngular (s:ℕ)(r:ℝ):ℝ:=∫x in (0:ℝ)..1,x^s*(1-x)^s/(angularD r x)^(s+1)
def angularMass(s:ℕ):ℝ:=∫x in (0:ℝ)..1,x^s*(1-x)^s
def angularPole (s:ℕ)(r:ℝ):ℝ:=∫x in (0:ℝ)..1,angP s x/angularD r x

theorem angular_pole_exact {r:ℝ}(R:0≤r)(H:r<1)(s:ℕ):
    angularPole s r=(4*r)^s*radialAngular s r:=by
  have A:=measured_transfer s (kj r) (kj_contOn R H) (fun n x X=>kj_deriv R H X.2.le n)
  have E:∀x:ℝ, angP s x*kj r 0 x=angP s x/angularD r x:=by
    intro x;unfold kj;simp;ring
  simp_rw [E] at A
  change angularPole s r=_ at A
  rw [A]
  have F:∀x:ℝ,kj r s x*(x^s*(1-x)^s)=
      ((4*r)^s*(s.factorial:ℝ))*(x^s*(1-x)^s/(angularD r x)^(s+1)):=by
    intro x;unfold kj;ring
  simp_rw [F,intervalIntegral.integral_const_mul]
  have B:(s.factorial:ℝ)≠0:=by positivity
  unfold radialAngular
  field_simp [B] <;> ring

lemma angularMass_pos(s:ℕ):0<angularMass s:=by
  unfold angularMass
  apply intervalIntegral.integral_pos (by norm_num)
  · exact ((continuous_id.pow s).mul ((continuous_const.sub continuous_id).pow s)).continuousOn
  · intro x X
    exact mul_nonneg (pow_nonneg X.1.le _) (pow_nonneg (sub_nonneg.mpr X.2) _)
  · exact ⟨1/2,by norm_num,by positivity⟩

#print axioms angular_pole_exact
#print axioms angularMass_pos
end AdS5CFT4.Localization.UnequalDefect
