import AdS5CFT4.Localization.CircleLadderReduced
/-! Exact primitive tower of an arbitrary finite real cosine polynomial,
with genuine derivative/FTC and actual integral on the whole period. -/
noncomputable section
open Real Finset Set MeasureTheory intervalIntegral
namespace AdS5CFT4.Localization.CircleLadder
def T:ℝ:=2*π
def w(k:ℕ):ℝ:=(k:ℝ)+1
def cosine (m:ℕ)(a:ℝ)(c:ℕ→ℝ)(x:ℝ):ℝ:=a+∑k∈range m,c k*cos (w k*x)
def sines (m:ℕ)(c:ℕ→ℝ)(x:ℝ):ℝ:=∑k∈range m,c k/(w k)*sin (w k*x)
def F(m:ℕ)(a:ℝ)(c:ℕ→ℝ)(x:ℝ):ℝ:=a*x+sines m c x
def G(m:ℕ)(a:ℝ)(c:ℕ→ℝ)(x:ℝ):ℝ:=a*x^2/2+∑k∈range m,c k/(w k)^2*(1-cos (w k*x))
def H(m:ℕ)(a:ℝ)(c:ℕ→ℝ)(x:ℝ):ℝ:=a*x^3/6+∑k∈range m,c k/(w k)^2*(x-sin (w k*x)/w k)
theorem w_pos(k:ℕ):0<w k:=by unfold w;positivity
theorem cosine_cont(m:ℕ)(a:ℝ)(c:ℕ→ℝ):Continuous (cosine m a c):=by unfold cosine;fun_prop
theorem sines_cont(m:ℕ)(c:ℕ→ℝ):Continuous (sines m c):=by unfold sines;fun_prop
theorem F_cont(m:ℕ)(a:ℝ)(c:ℕ→ℝ):Continuous (F m a c):=by unfold F sines;fun_prop
theorem G_cont(m:ℕ)(a:ℝ)(c:ℕ→ℝ):Continuous (G m a c):=by unfold G;fun_prop
theorem F_D(m:ℕ)(a:ℝ)(c:ℕ→ℝ)(x:ℝ):HasDerivAt (F m a c) (cosine m a c x) x:=by
  have P:HasDerivAt (fun t:ℝ↦a*t) a x:=by simpa using (hasDerivAt_id' x).const_mul a
  have Q(k:ℕ):HasDerivAt (fun t:ℝ↦c k/w k*sin (w k*t)) (c k*cos (w k*x)) x:=by
    convert (((hasDerivAt_id' x).const_mul (w k)).sin).const_mul (c k/w k) using 1
    field_simp [(w_pos k).ne'] <;> ring
  exact P.add (HasDerivAt.fun_sum (fun k _↦Q k))
theorem G_D(m:ℕ)(a:ℝ)(c:ℕ→ℝ)(x:ℝ):HasDerivAt (G m a c) (F m a c x) x:=by
  have P:HasDerivAt (fun t:ℝ↦a*t^2/2) (a*x) x:=by
    convert (((hasDerivAt_id' x).pow 2).const_mul a).div_const 2 using 1 <;>ring
  have Q(k:ℕ):HasDerivAt (fun t:ℝ↦c k/(w k)^2*(1-cos (w k*t))) (c k/w k*sin (w k*x)) x:=by
    convert ((((hasDerivAt_id' x).const_mul (w k)).cos).const_sub 1).const_mul (c k/(w k)^2) using 1
    field_simp [(w_pos k).ne'] <;> ring
  exact P.add (HasDerivAt.fun_sum (fun k _↦Q k))
theorem H_D(m:ℕ)(a:ℝ)(c:ℕ→ℝ)(x:ℝ):HasDerivAt (H m a c) (G m a c x) x:=by
  have P:HasDerivAt (fun t:ℝ↦a*t^3/6) (a*x^2/2) x:=by
    convert (((hasDerivAt_id' x).pow 3).const_mul a).div_const 6 using 1 <;>ring
  have Q(k:ℕ):HasDerivAt (fun t:ℝ↦c k/(w k)^2*(t-sin (w k*t)/w k))
      (c k/(w k)^2*(1-cos (w k*x))) x:=by
    convert ((hasDerivAt_id' x).sub ((((hasDerivAt_id' x).const_mul (w k)).sin).div_const (w k))).const_mul (c k/(w k)^2) using 1
    field_simp [(w_pos k).ne'] <;> ring
  exact P.add (HasDerivAt.fun_sum (fun k _↦Q k))
theorem prim_F(m:ℕ)(a:ℝ)(c:ℕ→ℝ):prim (cosine m a c)=F m a c:=by
  funext x;unfold prim
  rw [integral_eq_sub_of_hasDerivAt (fun t _↦F_D m a c t) ((cosine_cont _ _ _).intervalIntegrable _ _)]
  simp [F,sines]
theorem prim_G(m:ℕ)(a:ℝ)(c:ℕ→ℝ):prim (F m a c)=G m a c:=by
  funext x;unfold prim
  rw [integral_eq_sub_of_hasDerivAt (fun t _↦G_D m a c t) ((F_cont _ _ _).intervalIntegrable _ _)]
  simp [G]
theorem prim_H(m:ℕ)(a:ℝ)(c:ℕ→ℝ):prim (G m a c)=H m a c:=by
  funext x;unfold prim
  rw [integral_eq_sub_of_hasDerivAt (fun t _↦H_D m a c t) ((G_cont _ _ _).intervalIntegrable _ _)]
  simp [H]
theorem sin_end(k:ℕ):sin (w k*T)=0:=by
  unfold w T;rw [show ((k:ℝ)+1)*(2*π)=(↑(2*(k+1):ℕ):ℝ)*π by push_cast;ring]
  exact sin_nat_mul_pi _
theorem F_end(m:ℕ)(a:ℝ)(c:ℕ→ℝ):F m a c T=a*T:=by simp [F,sines,sin_end]
theorem H_end(m:ℕ)(a:ℝ)(c:ℕ→ℝ):H m a c T=a*T^3/6+T*(∑k∈range m,c k/(w k)^2):=by
  simp only [H,sin_end,zero_div,sub_zero,mul_sum]
  congr 1
  apply sum_congr rfl;intro k _;ring
theorem sine_reflect(k:ℕ)(x:ℝ):sin (w k*(T-x))= -sin (w k*x):=by
  unfold w T
  rw [show ((k:ℝ)+1)*(2*π-x)=-(((k:ℝ)+1)*x)+(↑(k+1:ℕ):ℝ)*(2*π) by push_cast;ring,sin_add_nat_mul_two_pi,sin_neg]
theorem sines_reflect(m:ℕ)(c:ℕ→ℝ)(x:ℝ):sines m c (T-x)= -sines m c x:=by
  unfold sines;simp only [sine_reflect,mul_neg,sum_neg_distrib]
#print axioms prim_H
end AdS5CFT4.Localization.CircleLadder
