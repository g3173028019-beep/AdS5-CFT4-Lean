import AdS5CFT4.Localization.CircleLadderModes
/-! Genuine real Fourier orthogonality and period reflection for the
weighted primitive square. No angular distributions or delta functions
enter the finite winding kernel. -/
noncomputable section
open Real Finset Set MeasureTheory intervalIntegral
namespace AdS5CFT4.Localization.CircleLadder
theorem cos_period_ne {k:ℤ}(K:k≠0):(∫x in (0:ℝ)..T,cos ((k:ℝ)*x))=0:=by
  have N:(k:ℝ)≠0:=by exact_mod_cast K
  have H(x:ℝ):HasDerivAt (fun x↦sin ((k:ℝ)*x)/(k:ℝ)) (cos ((k:ℝ)*x)) x:=by
    convert ((hasDerivAt_id' x).const_mul (k:ℝ)).sin.div_const (k:ℝ) using 1
    field_simp [N]
  rw [integral_eq_sub_of_hasDerivAt (fun x _↦H x) ((continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
  unfold T
  rw [show (k:ℝ)*(2*π)=(↑(2*k:ℤ):ℝ)*π by push_cast;ring,sin_int_mul_pi]
  simp
theorem cos_diff_period(i j:ℕ):
    (∫x in (0:ℝ)..T,cos ((w i-w j)*x))=if i=j then T else 0:=by
  by_cases E:i=j
  · subst j;simp
  · rw [if_neg E,show w i-w j=(↑((i:ℤ)-j):ℝ) by unfold w;push_cast;ring]
    apply cos_period_ne;exact sub_ne_zero.mpr (by exact_mod_cast E)
theorem cos_plus_period(i j:ℕ):
    (∫x in (0:ℝ)..T,cos ((w i+w j)*x))=0:=by
  rw [show w i+w j=(↑((i:ℤ)+j+2):ℝ) by unfold w;push_cast;ring]
  apply cos_period_ne;omega
theorem sin_orth(i j:ℕ):
    (∫x in (0:ℝ)..T,sin (w i*x)*sin (w j*x))=if i=j then T/2 else 0:=by
  have Q(x:ℝ):sin (w i*x)*sin (w j*x)=(cos ((w i-w j)*x)-cos ((w i+w j)*x))/2:=by
    rw [sub_mul,add_mul,cos_sub,cos_add];ring
  simp_rw [Q,intervalIntegral.integral_div]
  rw [intervalIntegral.integral_sub,cos_diff_period,cos_plus_period]
  · split_ifs <;>ring
  all_goals apply Continuous.intervalIntegrable;fun_prop
theorem sines_sq(m:ℕ)(c:ℕ→ℝ):
    (∫x in (0:ℝ)..T,(sines m c x)^2)=(T/2)*∑k∈range m,(c k/w k)^2:=by
  let h(k:ℕ)(x:ℝ):ℝ:=c k/w k*sin (w k*x)
  have C (k:ℕ):Continuous (h k):=by unfold h;fun_prop
  have Q(x:ℝ):(sines m c x)^2=∑i∈range m,∑j∈range m,h i x*h j x:=by
    unfold sines h;rw [sq,sum_mul];simp_rw [mul_sum]
  simp_rw [Q]
  rw [intervalIntegral.integral_finsetSum (fun i _↦by
    apply Continuous.intervalIntegrable;exact continuous_finsetSum _ (fun j _↦(C i).mul (C j)))]
  have A (i:ℕ):(∫x in (0:ℝ)..T,∑j∈range m,h i x*h j x)=
      ∑j∈range m, (c i/w i)*(c j/w j)*(if i=j then T/2 else 0):=by
    have D (j:ℕ):Continuous (fun x:ℝ↦h i x*h j x):=(C i).mul (C j)
    rw [intervalIntegral.integral_finsetSum (fun j _↦(D j).intervalIntegrable _ _)]
    apply sum_congr rfl;intro j _
    have E(x:ℝ):h i x*h j x=(c i/w i)*(c j/w j)*(sin (w i*x)*sin (w j*x)):=by unfold h;ring
    simp_rw [E,intervalIntegral.integral_const_mul,sin_orth]
  simp_rw [A]
  rw [mul_sum]
  apply sum_congr rfl;intro i I
  rw [sum_eq_single i]
  · simp;ring
  · intro j _ J;rw [if_neg (Ne.symm J)];ring
  · intro J;exact (J I).elim
theorem weighted_even {h:ℝ→ℝ}(C:Continuous h)(R:∀x,h (T-x)=h x):
    (∫x in (0:ℝ)..T,(T-x)*h x)=T/2*(∫x in (0:ℝ)..T,h x):=by
  have J:=integral_comp_sub_left (fun x:ℝ↦(T-x)*h x) (a:=0) (b:=T) T
  simp only [sub_self,sub_zero,sub_sub_cancel,R] at J
  have A:Continuous (fun x:ℝ↦(T-x)*h x):=(continuous_const.sub continuous_id).mul C
  have B:Continuous (fun x:ℝ↦x*h x):=continuous_id.mul C
  have E:(∫x in (0:ℝ)..T,(T-x)*h x)+(∫x in (0:ℝ)..T,x*h x)=T*(∫x in (0:ℝ)..T,h x):=by
    rw [←intervalIntegral.integral_add (A.intervalIntegrable _ _) (B.intervalIntegrable _ _),←intervalIntegral.integral_const_mul]
    apply integral_congr;intro x _;ring
  linarith
theorem odd_cross(m:ℕ)(c:ℕ→ℝ):
    (∫x in (0:ℝ)..T,(T-x)*x*sines m c x)=0:=by
  let f:=fun x:ℝ↦(T-x)*x*sines m c x
  have J:=integral_comp_sub_left f (a:=0) (b:=T) T
  rw [sub_self,sub_zero] at J
  have E(x:ℝ):f (T-x)= -f x:=by unfold f;rw [sines_reflect];ring
  simp_rw [E,intervalIntegral.integral_neg] at J
  linarith
theorem weighted_sines_sq(m:ℕ)(c:ℕ→ℝ):
    (∫x in (0:ℝ)..T,(T-x)*(sines m c x)^2)=T^2/4*∑k∈range m,(c k/w k)^2:=by
  have A:Continuous (fun x:ℝ↦(sines m c x)^2):=(sines_cont m c).pow 2
  rw [weighted_even A (fun x↦by rw [sines_reflect,neg_sq]),sines_sq];ring
theorem weighted_x_sq:(∫x in (0:ℝ)..T,(T-x)*x^2)=T^4/12:=by
  have H(x:ℝ):HasDerivAt (fun t:ℝ↦T*t^3/3-t^4/4) ((T-x)*x^2) x:=by
    convert ((((hasDerivAt_id' x).pow 3).const_mul T).div_const 3).sub (((hasDerivAt_id' x).pow 4).div_const 4) using 1 <;>ring
  rw [integral_eq_sub_of_hasDerivAt (fun x _↦H x) (by apply Continuous.intervalIntegrable;fun_prop)]
  ring
theorem weighted_F_sq(m:ℕ)(a:ℝ)(c:ℕ→ℝ):
    (∫x in (0:ℝ)..T,(T-x)*(F m a c x)^2)=a^2*T^4/12+T^2/4*∑k∈range m,(c k/w k)^2:=by
  have E(x:ℝ):(T-x)*(F m a c x)^2=a^2*((T-x)*x^2)+2*a*((T-x)*x*sines m c x)+(T-x)*(sines m c x)^2:=by
    unfold F;ring
  have A:Continuous (fun x:ℝ↦a^2*((T-x)*x^2)):=by fun_prop
  have B:Continuous (fun x:ℝ↦2*a*((T-x)*x*sines m c x)):=
    continuous_const.mul (((continuous_const.sub continuous_id).mul continuous_id).mul (sines_cont m c))
  have D:Continuous (fun x:ℝ↦(T-x)*(sines m c x)^2):=(continuous_const.sub continuous_id).mul ((sines_cont m c).pow 2)
  have AB:Continuous (fun x:ℝ↦a^2*((T-x)*x^2)+2*a*((T-x)*x*sines m c x)):=A.add B
  simp_rw [E]
  rw [intervalIntegral.integral_add (AB.intervalIntegrable _ _) (D.intervalIntegrable _ _),
    intervalIntegral.integral_add (A.intervalIntegrable _ _) (B.intervalIntegrable _ _),intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,weighted_x_sq,odd_cross,weighted_sines_sq]
  ring
#print axioms weighted_F_sq
end AdS5CFT4.Localization.CircleLadder
