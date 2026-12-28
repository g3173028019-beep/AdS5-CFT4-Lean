import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic
/-! Actual Euler representation of the unique selected spherical
tip-regular hypergeometric branch. The exponent a=(ℓ−1)/2≥1/2,
b=a+1/2=ℓ/2. For n=0,1,2 define independently differentiated
kernels u^{b−1+n}(1−u)^{a+1}(1−tu)^{−a−n}. The n=0,1
UV majorants are uniformly integrable all the way to t=1,
whereas n=2 need only locally inside. -/
noncomputable section
namespace AdS5CFT4.Gauge.SphereShape
open Real Set Filter MeasureTheory
open scoped Topology

def ek(a:ℝ)(n:ℕ)(t u:ℝ):ℝ:=
    u^(a-1/2+(n:ℝ))*(1-u)^(a+1)*(1-t*u)^(-(a+(n:ℝ)))
def ef(a:ℝ)(n:ℕ)(t:ℝ):ℝ:=
    ∫u in Ioo (0:ℝ) 1,ek a n t u
lemma base_pos {t u:ℝ}(ht:t≤1)(hu:u∈Ioo (0:ℝ) 1):0<1-t*u:=by
  have B:=mul_le_mul_of_nonneg_right ht hu.1.le
  linarith [hu.2]
lemma ek_pos(a:ℝ)(n:ℕ){t u:ℝ}(ht:t≤1)(hu:u∈Ioo (0:ℝ) 1):0<ek a n t u:=by
  unfold ek
  exact mul_pos (mul_pos (rpow_pos_of_pos hu.1 _) (rpow_pos_of_pos (sub_pos.mpr hu.2) _))
    (rpow_pos_of_pos (base_pos ht hu) _)
lemma ek_measurable(a:ℝ)(n:ℕ)(t:ℝ):Measurable (ek a n t):=by
  unfold ek
  fun_prop
lemma ek_jet(a:ℝ)(n:ℕ){t u:ℝ}(ht:t≤1)(hu:u∈Ioo (0:ℝ) 1):
    HasDerivAt (fun t=>ek a n t u) ((a+(n:ℝ))*ek a (n+1) t u) t:=by
  have B:=base_pos ht hu
  have S:HasDerivAt (fun t:ℝ=>1-t*u) (-u) t:=by
    simpa using ((hasDerivAt_id t).mul_const u).const_sub 1
  have P:=((Real.hasDerivAt_rpow_const (p:=-(a+(n:ℝ))) (Or.inl B.ne')).comp t S).const_mul
      (u^(a-1/2+(n:ℝ))*(1-u)^(a+1))
  apply P.congr_deriv
  unfold ek
  simp only [Nat.cast_add,Nat.cast_one]
  have E:u^(a-1/2+(n:ℝ)+1)=u^(a-1/2+(n:ℝ))*u:=by rw [rpow_add hu.1,rpow_one]
  rw [show a-1/2+((n:ℝ)+1)=a-1/2+(n:ℝ)+1 by ring,E]
  rw [show -(a+(n:ℝ))-1= -(a+((n:ℝ)+1)) by ring]
  ring

lemma ek_local_bound {a s t u:ℝ}(ha:1/2≤a)(sp:0≤s)(hs:s<1)(ht:t≤s)(n:ℕ)
    (hu:u∈Ioo (0:ℝ) 1):
    ‖ek a n t u‖≤(1-s)^(-(a+(n:ℝ))):=by
  have up:0<u:=hu.1
  have U:0<1-u:=sub_pos.mpr hu.2
  have T:0<1-t*u:=base_pos (ht.trans hs.le) hu
  have P:1-s≤1-t*u:=by
    have H:=mul_le_mul_of_nonneg_right ht hu.1.le
    have J:=mul_le_mul_of_nonneg_left hu.2.le sp
    linarith
  rw [Real.norm_eq_abs,abs_of_pos (ek_pos a n (ht.trans hs.le) hu)]
  unfold ek
  have A:0≤a-1/2+(n:ℝ):=by linarith [Nat.cast_nonneg (α:=ℝ) n]
  have B:u^(a-1/2+(n:ℝ))≤1:=rpow_le_one hu.1.le hu.2.le A
  have C:(1-u)^(a+1)≤1:=rpow_le_one (by linarith [hu.2]) (by linarith [hu.1]) (by linarith)
  have D: u^(a-1/2+(n:ℝ))*(1-u)^(a+1)≤1:=by
    calc _≤1*1:=mul_le_mul B C (by positivity) zero_le_one
         _=1:=by ring
  exact (mul_le_of_le_one_left (by positivity) D).trans
    (rpow_le_rpow_of_nonpos (sub_pos.mpr hs) P (by linarith [Nat.cast_nonneg (α:=ℝ) n]))

lemma ek_endpoint(a:ℝ)(n:ℕ){u:ℝ}(hu:u∈Ioo (0:ℝ) 1):
    ek a n 1 u=u^(a-1/2+(n:ℝ))*(1-u)^(1-(n:ℝ)):=by
  unfold ek
  rw [one_mul,mul_assoc,←rpow_add (sub_pos.mpr hu.2)]
  congr 2
  ring

lemma ek_UV_bound {a t u:ℝ}(ha:1/2≤a)(ht:t≤1)(n:ℕ)(hn:n≤1)
    (hu:u∈Ioo (0:ℝ) 1):‖ek a n t u‖≤1:=by
  have up:0<u:=hu.1
  have U:0<1-u:=sub_pos.mpr hu.2
  rw [Real.norm_eq_abs,abs_of_pos (ek_pos a n ht hu)]
  have H:1-u≤1-t*u:=by
    have J:=mul_le_mul_of_nonneg_right ht hu.1.le
    linarith
  have B:0≤a-1/2+(n:ℝ):=by linarith [Nat.cast_nonneg (α:=ℝ) n]
  have C:0≤1-(n:ℝ):=by exact sub_nonneg.mpr (by exact_mod_cast hn)
  have E:u^(a-1/2+(n:ℝ))≤1:=rpow_le_one hu.1.le hu.2.le B
  calc
    ek a n t u ≤ ek a n 1 u:=by
      unfold ek
      simp only [one_mul]
      exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos (sub_pos.mpr hu.2) H
        (by linarith [Nat.cast_nonneg (α:=ℝ) n])) (by positivity)
    _ = _ :=ek_endpoint a n hu
    _ ≤ 1*1:=mul_le_mul E (rpow_le_one (by linarith [hu.2]) (by linarith [hu.1]) C)
        (by positivity) zero_le_one
    _=1:=by ring
#print axioms ek_jet
#print axioms ek_local_bound
#print axioms ek_UV_bound
end AdS5CFT4.Gauge.SphereShape
