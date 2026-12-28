import AdS5CFT4.Moduli.D3NearBounds

/-! The original full-warp and flat equations can be compared all the
way to x=a. The short-range perturbation is not uniformly small
pointwise at that radius, but its subtracted integral is O(a). -/
noncomputable section
namespace AdS5CFT4.Moduli.Absorb.Near
open Complex Real Set MeasureTheory
open scoped Topology
def stateSize {a:ℝ}(D:Data a):ℝ:=2*‖D.g 1‖+‖D.v 1‖/2
def shift {a:ℝ}(D:Data a)(E:Data 0):ℝ:=‖D.g 1-E.g 1‖+‖D.v 1-E.v 1‖/4
theorem potential_error {a x t:ℝ}(ha:0<a)(h1:a≤x)(h2:x≤t):
    K x t*(a^4/t^4)≤a/4 :=by
  have ht:=ha.trans_le (h1.trans h2)
  have k:=kernel_pos (ha.trans_le h1) h2
  have wt:a^3≤t^3:=by gcongr;exact h1.trans h2
  calc
    _ ≤ t/4*(a^4/t^4):=mul_le_mul_of_nonneg_right k.2 (by positivity)
    _ = a/4*(a^3/t^3):=by field_simp <;> ring
    _ ≤ a/4*1:=mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).mpr wt) (by positivity)
    _ = _:=by ring

theorem near_difference {a x:ℝ}(D:Data a)(E:Data 0)(hx:0<x)(le:x≤1):
    D.g x-E.g x=(D.g 1-E.g 1)-(K x 1:ℂ)*(D.v 1-E.v 1)-
      ∫t in x..1,((K x t:ℂ)*(V a t:ℂ)*D.g t-(K x t:ℂ)*(V 0 t:ℂ)*E.g t) :=by
  have ci {b:ℝ} (F:Data b):IntervalIntegrable
      (fun t↦(K x t:ℂ)*(V b t:ℂ)*F.g t) volume x 1:=by
    apply ContinuousOn.intervalIntegrable
    intro t h;have ht:0<t:=hx.trans_le ((uIcc_of_le le) ▸ h).1
    have dc:=(F.d t ht).continuousAt
    apply ContinuousAt.continuousWithinAt
    unfold V K;fun_prop (disch:=positivity)
  rw [intervalIntegral.integral_sub (ci D) (ci E),near_integral D hx le,near_integral E hx le];ring

theorem comparison_point {a x M:ℝ}(D:Data a)(E:Data 0)(ha:0<a)(hax:a≤x)(hx:x≤1)
    (non:0≤M)(bound:∀t∈Icc a 1,‖D.g t-E.g t‖≤M):
    ‖D.g x-E.g x‖ ≤shift D E+M/4+a*stateSize D/4 :=by
  have xp:=ha.trans_le hax
  have S0:0≤stateSize D:=by unfold stateSize;positivity
  have kernel(t:ℝ)(ht:t∈uIoc x 1):
      ‖(K x t:ℂ)*(V a t:ℂ)*D.g t-(K x t:ℂ)*(V 0 t:ℂ)*E.g t‖≤M/4+a*stateSize D/4 :=by
    rw [uIoc_of_le hx] at ht
    have k:=kernel_pos xp ht.1.le
    have tp:=xp.trans ht.1
    have k0:K x t≤1/4:=k.2.trans (by linarith [ht.2])
    have p:=bound t ⟨hax.trans ht.1.le,ht.2⟩
    have old:=uniform_at_crossover D ha (hax.trans hx) t ⟨hax.trans ht.1.le,ht.2⟩
    have d: (K x t:ℂ)*(V a t:ℂ)*D.g t-(K x t:ℂ)*(V 0 t:ℂ)*E.g t=
      (K x t:ℂ)*(D.g t-E.g t)+((K x t*(a^4/t^4):ℝ):ℂ)*D.g t:=by simp [V];ring
    rw [d]
    apply (norm_add_le _ _).trans
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg k.1,
      abs_of_nonneg (show 0≤a^4/t^4 by positivity)]
    have ek:=mul_le_mul k0 p (norm_nonneg _) (by norm_num)
    have ep:=mul_le_mul (potential_error ha hax ht.1.le) old (norm_nonneg _) (by positivity)
    change _ ≤ a/4*stateSize D at ep
    linarith
  have inte:=intervalIntegral.norm_integral_le_of_norm_le_const kernel
  rw [abs_of_nonneg (sub_nonneg.mpr hx)] at inte
  have c:=inte.trans (mul_le_of_le_one_right (by positivity) (show 1-x≤1 by linarith))
  have k:=kernel_pos xp hx
  have e:=mul_le_mul_of_nonneg_right k.2 (norm_nonneg (D.v 1-E.v 1))
  have exactK:‖(K x 1:ℂ)*(D.v 1-E.v 1)‖=K x 1*‖D.v 1-E.v 1‖:=by simp [norm_mul,Real.norm_eq_abs,abs_of_nonneg k.1]
  rw [near_difference D E xp hx]
  apply (norm_sub_le _ _).trans
  apply (add_le_add (norm_sub_le _ _) c).trans
  unfold shift;rw [exactK];linarith

theorem uniform_comparison {a:ℝ}(D:Data a)(E:Data 0)(ha:0<a)(le:a≤1):
    ∀x∈Icc a 1, ‖D.g x-E.g x‖≤ 2*shift D E + a*stateSize D :=by
  have c:ContinuousOn (fun x↦‖D.g x-E.g x‖) (Icc a 1):=fun x hx↦
    (((D.d x (ha.trans_le hx.1)).continuousAt.sub (E.d x (ha.trans_le hx.1)).continuousAt).norm).continuousWithinAt
  obtain ⟨y,hy,pk⟩:=isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr le) c
  have cmp:=comparison_point D E ha hy.1 hy.2 (norm_nonneg _) (fun t ht↦pk ht)
  have e:0≤shift D E:=by unfold shift;positivity
  have s:0≤a*stateSize D:=by unfold stateSize;positivity
  intro x hx;have m:‖D.g x-E.g x‖≤‖D.g y-E.g y‖:=pk hx
  linarith

#print axioms uniform_comparison
end AdS5CFT4.Moduli.Absorb.Near
