import AdS5CFT4.Moduli.D3NearVolterra

/-! Uniform control down to x=a, where the two terms in the D3 wave
potential are equal. Boundedness follows from the integral kernel on
the *whole* interval; it is not an assumption about the family. -/
noncomputable section
namespace AdS5CFT4.Moduli.Absorb.Near
open Complex Real Set MeasureTheory
open scoped Topology
theorem V_bound {a t:ℝ}(ha:0<a)(h:a≤t):0≤V a t ∧ V a t≤2 :=by
  have ht:=ha.trans_le h
  have lt:a^4≤t^4:=by gcongr
  unfold V
  constructor
  · positivity
  · have e:a^4/t^4≤1:=(div_le_one (by positivity)).mpr lt
    linarith

theorem point_bound {a x M:ℝ}(D:Data a)(ha:0<a)(hax:a≤x)(hx:x≤1)
    (non:0≤M)(bound:∀t∈Icc a 1,‖D.g t‖≤M):
    ‖D.g x‖≤‖D.g 1‖+‖D.v 1‖/4+M/2 :=by
  have xp:=ha.trans_le hax
  have kernel(t:ℝ)(ht:t∈uIoc x 1):‖(K x t:ℂ)*(V a t:ℂ)*D.g t‖≤M/2 :=by
    rw [uIoc_of_le hx] at ht
    have k:=kernel_pos xp ht.1.le
    have v:=V_bound ha (hax.trans ht.1.le)
    have k0:K x t≤1/4:=k.2.trans (by linarith [ht.2])
    have p:=bound t ⟨hax.trans ht.1.le,ht.2⟩
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg k.1,abs_of_nonneg v.1]
    calc
      _ ≤ (1/4:ℝ)*2*M:=by
        exact mul_le_mul (mul_le_mul k0 v.2 v.1 (by norm_num)) p (norm_nonneg _) (by norm_num)
      _ = _:=by ring
  have inte:=intervalIntegral.norm_integral_le_of_norm_le_const kernel
  have k:=kernel_pos xp hx
  have pref:‖(K x 1:ℂ)*D.v 1‖≤‖D.v 1‖/4 :=by
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg k.1]
    exact (mul_le_mul_of_nonneg_right k.2 (norm_nonneg _)).trans_eq (by ring)
  rw [near_integral D xp hx]
  have tri:=norm_sub_le (D.g 1-(K x 1:ℂ)*D.v 1)
      (∫t in x..1,(K x t:ℂ)*(V a t:ℂ)*D.g t)
  rw [abs_of_nonneg (by linarith :0≤1-x)] at inte
  nlinarith [norm_sub_le (D.g 1) ((K x 1:ℂ)*D.v 1)]

theorem uniform_at_crossover {a:ℝ}(D:Data a)(ha:0<a)(h:a≤1):
    ∀x∈Icc a 1,‖D.g x‖≤2*‖D.g 1‖+‖D.v 1‖/2 :=by
  have c:ContinuousOn (fun x↦‖D.g x‖) (Icc a 1):=fun x hx↦((D.d x (ha.trans_le hx.1)).continuousAt.norm).continuousWithinAt
  obtain ⟨y,hy,max⟩:=isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr h) c
  have z:=point_bound D ha hy.1 hy.2 (norm_nonneg _) (fun t ht↦max ht)
  intro x hx
  have e : ‖D.g x‖ ≤ ‖D.g y‖ := max hx
  linarith

#print axioms uniform_at_crossover
end AdS5CFT4.Moduli.Absorb.Near
