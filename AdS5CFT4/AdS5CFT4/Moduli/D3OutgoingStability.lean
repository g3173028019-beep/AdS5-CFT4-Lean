import AdS5CFT4.Moduli.D3GlobalOutgoing

/-! The true unit-outgoing D3 scattering state at x=1 converges to
the free outgoing solution with O(a⁴) error. This is fixed point
stability of the original complex transport, not a phase-blind
continuity or analytic scattering input. -/
noncomputable section
namespace AdS5CFT4.Moduli.Absorb.Outer
open Complex Real Set Filter MeasureTheory
open scoped Topology
theorem G_param {t:ℝ}(a:ℝ)(h0:0≤t)(h:t≤1)(v:V2):
    ‖G a 1 t v-G 0 1 t v‖≤a^4*‖v‖ :=by
  have one:‖v.1+osc (-2/(1*t))*v.2‖≤2*‖v‖:=by
    apply (norm_add_le _ _).trans;rw [norm_mul,osc_norm,one_mul];linarith [norm_fst_le v,norm_snd_le v]
  have two:‖osc (2/(1*t))*v.1+v.2‖≤2*‖v‖:=by
    apply (norm_add_le _ _).trans;rw [norm_mul,osc_norm,one_mul];linarith [norm_fst_le v,norm_snd_le v]
  have eq:Q a 1 t-Q 0 1 t=a^4*t^2:=by simp [Q] <;> ring
  have bound : 0≤Q a 1 t-Q 0 1 t ∧ Q a 1 t-Q 0 1 t≤a^4:=by
    rw [eq];constructor
    · positivity
    · exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ h0 h)
  have part(b u:ℂ)(bb:‖b‖=1/2)(uu:‖u‖≤2*‖v‖):
      ‖b*(Q a 1 t:ℂ)*u-b*(Q 0 1 t:ℂ)*u‖≤a^4*‖v‖ :=by
    rw [show b*(Q a 1 t:ℂ)*u-b*(Q 0 1 t:ℂ)*u=b*((Q a 1 t-Q 0 1 t:ℝ):ℂ)*u by push_cast;ring]
    simp only [norm_mul,bb,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg bound.1]
    nlinarith only [mul_le_mul (show (1/2:ℝ)*(Q a 1 t-Q 0 1 t) ≤ (1/2)*a^4 by linarith [bound.2]) uu (norm_nonneg _) (by positivity)]
  rw [norm_prod_le_iff]
  exact ⟨part _ _ (by simp [norm_div]) one,part _ _ (by simp [norm_div]) two⟩

theorem op_param(a:ℝ)(X:Ban)(s:Seg):
    ‖(op (k:=10) (by norm_num) a (R:=1) (by norm_num) X) s-
      (op (k:=10) (by norm_num) 0 (R:=1) (by norm_num) X) s‖≤Real.exp 10*a^4*‖X‖ :=by
  have ia:=integ_int (k:=10) (by norm_num) a (R:=1) (by norm_num) X s.property
  have ib:=integ_int (k:=10) (by norm_num) 0 (R:=1) (by norm_num) X s.property
  have bound(t:ℝ)(ht:t∈uIoc 0 (s:ℝ)):
      ‖integ 10 a 1 X t-integ 10 0 1 X t‖≤Real.exp 10*a^4*‖X‖:=by
    rw [uIoc_of_le s.property.1] at ht
    have t1:=ht.2.trans s.property.2
    rw [integ,integ,←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    have x:=G_param a ht.1.le t1 (lift X t)
    have m:=X.norm_coe_le_norm (clip t)
    have e:Real.exp (10*t)≤Real.exp 10:=Real.exp_le_exp.mpr (by linarith)
    calc
      _ ≤ Real.exp 10*(a^4*‖X‖):=mul_le_mul e (x.trans (mul_le_mul_of_nonneg_left m (by positivity)))
        (norm_nonneg _) (Real.exp_pos _).le
      _ = _ :=by ring
  have ii:=intervalIntegral.norm_integral_le_of_norm_le_const bound
  change ‖Real.exp (-10*(s:ℝ)) • (∫t in 0..(s:ℝ),integ 10 a 1 X t)-
    Real.exp (-10*(s:ℝ)) • (∫t in 0..(s:ℝ),integ 10 0 1 X t)‖≤_
  rw [←smul_sub,←intervalIntegral.integral_sub ia ib,norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  rw [sub_zero,abs_of_nonneg s.property.1] at ii
  have pos:0≤Real.exp 10*a^4*‖X‖:=by positivity
  exact (mul_le_mul (Real.exp_le_one_iff.mpr (by linarith [s.property.1])) (ii.trans
      (mul_le_of_le_one_right pos s.property.2)) (norm_nonneg _) (by norm_num)).trans_eq (by ring)

theorem small_ready {a:ℝ}(non:0≤a)(le:a≤1):2*cBound a 1≤10:=by
  have p:=pow_le_one₀ non le (n:=4)
  unfold cBound;norm_num;linarith
def refW:Ban:=fixed (k:=10) (by norm_num) 0 (R:=1) (by norm_num) (small_ready le_rfl zero_le_one)
theorem boundary_stable {a:ℝ}(non:0≤a)(le:a≤1):
    ‖full a 1-full 0 1‖ ≤ Real.exp 10 * (2*(Real.exp 10*a^4*‖refW‖)) :=by
  have h:=small_ready non le
  let X:=fixed (k:=10) (by norm_num) a (R:=1) (by norm_num) h
  have ef:=fixed_eq (k:=10) (by norm_num) 0 (R:=1) (by norm_num) (small_ready le_rfl zero_le_one)
  change aff (k:=10) (by norm_num) 0 (R:=1) (by norm_num) refW=refW at ef
  have err:dist refW (aff (k:=10) (by norm_num) a (R:=1) (by norm_num) refW)≤Real.exp 10*a^4*‖refW‖:=by
    nth_rw 1 [←ef];rw [dist_comm,dist_eq_norm]
    apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro s;change ‖(seed 10 s+_)-(seed 10 s+_)‖≤_
    rw [add_sub_add_left_eq_sub];exact op_param a refW s
  have delta:= (contract (k:=10) (by norm_num) a (R:=1) (by norm_num) h).dist_fixedPoint_le refW
  change dist refW X ≤ _ at delta
  have dist:‖X-refW‖≤2*(Real.exp 10*a^4*‖refW‖):=by
    rw [←dist_eq_norm,dist_comm];norm_num at delta;linarith
  have val(b:ℝ)(hb:2*cBound b 1≤10):
      full b 1=Real.exp 10 • (fixed (k:=10) (by norm_num) b (R:=1) (by norm_num) hb) (⟨1,zero_le_one,le_rfl⟩:Seg) :=by
    have iv:=ivp_unique (a:=b) (R:=1) (by norm_num) (natural b 1 (by norm_num))
      (can (k:=10) (by norm_num) b (by norm_num) hb) (s:=1) ⟨zero_le_one,le_rfl⟩
    rw [read_at (R:=1) (by norm_num) zero_le_one le_rfl,div_one,iv]
    simp [can,unwind,lift,clip,AdS5CFT4.Gauge.ShearVolterra.clip,projIcc_of_mem]
  rw [val a h,val 0 (small_ready le_rfl zero_le_one),←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left (((X-refW).norm_coe_le_norm _).trans dist) (Real.exp_pos _).le
theorem boundary_limit : Tendsto (fun a:ℝ↦full a 1) (𝓝[>] 0) (𝓝 (full 0 1)) :=by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have sm:Tendsto (fun a:ℝ↦a) (𝓝[>] 0) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
  apply squeeze_zero' (.of_forall fun _↦norm_nonneg _) _
    (by simpa using ((((sm.pow 4).const_mul (Real.exp 10)).mul_const ‖refW‖).const_mul 2).const_mul (Real.exp 10))
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ)),mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0:ℝ)<1 by norm_num))] with a h le
  exact boundary_stable (le_of_lt h) (le_of_lt le)

#print axioms boundary_limit
end AdS5CFT4.Moduli.Absorb.Outer
