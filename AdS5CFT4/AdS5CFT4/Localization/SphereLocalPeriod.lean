import AdS5CFT4.Localization.SphereWilsonPeriod
/-! # Actual mixed local/1/8-BPS circular Wilson contraction on S²
Giombi–Pestun arXiv:0906.1572 §3.1–3.2. The variable local
polarization is (x¹,x²,x³,i,0,0), not a fixed scalar species. The
free mixed 4d contraction uses the literal x×dx coupling and actual
separated Euclidean denominator. Its full period at an arbitrary
insertion (including both poles) depends only on which cap contains
the point. The original complex local/local contraction is likewise
constant at all separated points. This is a leading-order test, not
a proof of interacting localization.
-/
open Real Set MeasureTheory
noncomputable section
namespace AdS5CFT4.Localization.SphereLocalPeriod
open SphereWilsonGeometry SphereWilsonPeriod

def pol(a s:ℝ):Fin 6→ℂ:=
  ![(circle a s 0:ℂ),(circle a s 1:ℂ),(circle a s 2:ℂ),Complex.I,0,0]
def bilinear (u v:Fin 6→ℂ):ℂ:=∑i,u i*v i
theorem pol_dot(a b t s:ℝ):bilinear (pol a t) (pol b s)=(dot (circle a t) (circle b s):ℂ)-1:=by
  simp [bilinear,pol,dot,Fin.sum_univ_succ]
  push_cast
  ring
theorem null(a t:ℝ):bilinear (pol a t) (pol a t)=0:=by
  rw [pol_dot,unit]
  norm_num
theorem dot_sep(a b t s:ℝ):distSq a b t s=2-2*dot (circle a t) (circle b s):=by
  unfold distSq
  have H:dot (circle a t) (circle a t)=1:=unit a t
  have J:dot (circle b s) (circle b s)=1:=unit b s
  unfold dot at H J ⊢
  simp only [Pi.sub_apply,sub_mul,mul_sub,Finset.sum_sub_distrib]
  have E:(∑i:Fin 3,circle b s i*circle a t i)=∑i:Fin 3,circle a t i*circle b s i:=by
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [E,H,J]
  ring
def localKernel(a b t s:ℝ):ℂ:=bilinear (pol a t) (pol b s)/(distSq a b t s:ℂ)
theorem local_constant {a b t s:ℝ}(P:distSq a b t s≠0):
    localKernel a b t s= -(1/2:ℂ):=by
  unfold localKernel
  rw [pol_dot]
  apply (div_eq_iff (by exact_mod_cast P)).2
  rw [dot_sep]
  push_cast
  ring

def mixedKernel(a b t s:ℝ):ℝ:=dot (scalar a t) (circle b s)/distSq a b t s
def mixedReduced(a b u:ℝ):ℝ:=
  (cos a+(cos b-cos a)/den (A a b) (B a b) u)/2

theorem mixed_numerator(a b t s:ℝ):
    dot (scalar a t) (circle b s)=cos a*den (A a b) (B a b) (t-s)+cos b-cos a:=by
  rw [scalar_explicit]
  unfold dot den A B
  simp [circle,Fin.sum_univ_succ,cos_sub]
  linear_combination cos b*(sin_sq_add_cos_sq a)

theorem b_nonneg {a b:ℝ}(P:a∈Icc (0:ℝ) π)(Q:b∈Icc (0:ℝ) π):0≤B a b:=
  mul_nonneg (sin_nonneg_of_nonneg_of_le_pi P.1 P.2) (sin_nonneg_of_nonneg_of_le_pi Q.1 Q.2)

theorem mixed_actual {a b:ℝ}(P:a∈Icc (0:ℝ) π)(Q:b∈Icc (0:ℝ) π)(H:cos a≠cos b)(t s:ℝ):
    mixedKernel a b t s=mixedReduced a b (t-s):=by
  rw [mixedKernel,mixed_numerator,actual_sep]
  unfold mixedReduced
  have D:0<den (A a b) (B a b) (t-s):=den_pos (gap0 H) (b_nonneg P Q) _
  change _/(2*den (A a b) (B a b) (t-s))=_
  field_simp [D.ne'] <;>ring

theorem mixed_period(a b:ℝ):Function.Periodic (mixedReduced a b) (2*π):=by
  intro u
  simp only [mixedReduced,den,cos_add_two_pi]

theorem mixed_centered {a b:ℝ}(P:a∈Icc (0:ℝ) π)(Q:b∈Icc (0:ℝ) π)(H:cos a≠cos b):
    (∫u in -π..π,mixedReduced a b u)=π*(cos a+(cos b-cos a)/|cos a-cos b|):=by
  have D0:=gap0 H
  have BB:=b_nonneg P Q
  have F:Continuous (fun u ↦1/den (A a b) (B a b) u):=
    continuous_const.div (continuous_const.sub (continuous_cos.const_mul (B a b))) (fun u ↦(den_pos D0 BB u).ne')
  have C:IntervalIntegrable (fun u:ℝ ↦cos a) volume (-π) π:=intervalIntegrable_const
  have K:IntervalIntegrable (fun u ↦(cos b-cos a)*(1/den (A a b) (B a b) u)) volume (-π) π:=
    (F.intervalIntegrable _ _).const_mul _
  have E:(∫u in -π..π,mixedReduced a b u)=
      (∫u in -π..π,cos a+(cos b-cos a)*(1/den (A a b) (B a b) u))/2:=by
    rw [←intervalIntegral.integral_div]
    apply intervalIntegral.integral_congr
    intro u _
    unfold mixedReduced
    ring
  rw [E,intervalIntegral.integral_add C K,intervalIntegral.integral_const_mul,reciprocal D0 BB,
    intervalIntegral.integral_const,smul_eq_mul,discriminant,sqrt_sq_eq_abs]
  ring

theorem full_period {a b:ℝ}(P:a∈Icc (0:ℝ) π)(Q:b∈Icc (0:ℝ) π)(H:cos a≠cos b)(s:ℝ):
    (∫t in (0:ℝ)..2*π,mixedKernel a b t s)=π*(cos a+(cos b-cos a)/|cos a-cos b|):=by
  simp_rw [mixed_actual P Q H]
  rw [intervalIntegral.integral_comp_sub_right]
  have E:0-s+2*π=2*π-s:=by ring
  rw [←E,(mixed_period a b).intervalIntegral_add_eq (0-s) (-π)]
  rw [show -π+2*π=π by ring,mixed_centered P Q H]

theorem inside {a b:ℝ}(P:a∈Icc (0:ℝ) π)(Q:b∈Icc (0:ℝ) π)(H:cos a<cos b)(s:ℝ):
    (∫t in (0:ℝ)..2*π,mixedKernel a b t s)=south a/2:=by
  rw [full_period P Q H.ne s,abs_of_neg (sub_neg.mpr H)]
  unfold south
  field_simp [sub_ne_zero.mpr H.ne] <;>ring

theorem outside {a b:ℝ}(P:a∈Icc (0:ℝ) π)(Q:b∈Icc (0:ℝ) π)(H:cos b<cos a)(s:ℝ):
    (∫t in (0:ℝ)..2*π,mixedKernel a b t s)= -north a/2:=by
  rw [full_period P Q H.ne.symm s,abs_of_pos (sub_pos.mpr H)]
  unfold north
  field_simp [sub_ne_zero.mpr H.ne.symm] <;>ring

#print axioms null
#print axioms local_constant
#print axioms inside
#print axioms outside
end AdS5CFT4.Localization.SphereLocalPeriod
