import AdS5CFT4.Gauge.MagneticWallTrapping
/-! # Quantified attraction towards the AdS₅ side
Use integrating factors on the true magnetic-wall trajectories. In
particular no blackening function, numerical shooting table, assumed
logarithmic expansion, or bound taken from a different dimension enters. -/
noncomputable section
namespace AdS5CFT4.Gauge.MagneticWall.Flow
open Real Filter Set
open scoped Topology
theorem compare {y d:ℝ→ℝ} {a b k c:ℝ} (ab:a≤b) (D:∀t∈Icc a b,HasDerivAt y (d t) t)
    (le:∀t∈Icc a b,d t≤k*(y t-c)):y b-c≤exp (k*(b-a))*(y a-c):=by
  let g:=fun t=>exp (-k*(t-a))*(y t-c)
  have jet (t:ℝ) (ht:t∈Icc a b):HasDerivAt g (exp (-k*(t-a))*(d t-k*(y t-c))) t:=by
    apply (((((hasDerivAt_id' t).sub_const a).const_mul (-k)).exp).fun_mul ((D t ht).sub_const c)).congr_deriv;ring
  have anti:AntitoneOn g (Icc a b):=antitoneOn_of_deriv_nonpos (convex_Icc ..)
    (fun t ht=>(jet t ht).continuousAt.continuousWithinAt)
    (fun t ht=>(jet t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    (fun t ht=>by rw [(jet t (interior_subset ht)).deriv];exact mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le (sub_nonpos.mpr (le t (interior_subset ht))))
  have e:=anti (left_mem_Icc.mpr ab) (right_mem_Icc.mpr ab) ab
  change exp (-k*(b-a))*(y b-c)≤exp (-k*(a-a))*(y a-c) at e
  rw [sub_self,mul_zero,exp_zero,one_mul,neg_mul,exp_neg] at e
  simpa [←mul_assoc,(exp_pos (k*(b-a))).ne'] using mul_le_mul_of_nonneg_left e (exp_pos (k*(b-a))).le
theorem compare_lower {y d:ℝ→ℝ} {a b k c:ℝ} (ab:a≤b) (D:∀t∈Icc a b,HasDerivAt y (d t) t)
    (le:∀t∈Icc a b,k*(y t-c)≤d t):exp (k*(b-a))*(y a-c)≤y b-c:=by
  have s:=compare (y:=fun t=> -y t) (d:=fun t=> -d t) (c:=-c) (k:=k) ab (fun t ht=>(D t ht).neg)
    (fun t ht=>by linarith [le t ht])
  linarith
theorem slope_floor {x:E} (hx:x∈box) {a b:ℝ} (ha:0≤a) (ab:a≤b):
    (12-m x a)/18*(1-exp (-6*(b-a)))≤v x b:=by
  let c:=(12-m x a)/18
  have D (t:ℝ) (ht:t∈Icc a b):= (real_jets hx (ha.trans ht.1)).2
  have e:=compare_lower (c:=c) (k:=-6) ab D (by
    intro t ht;have S:=physical hx (ha.trans ht.1)
    have F:=(face (m x t) (v x t) S.1.1 S.2.1 S.1.2 S.2.2).2.2.1
    change _≤vEq _ _ _ at F;dsimp [c];linarith [m_antitone (box_region hx) ht.1])
  have v0:0≤v x a:=(physical hx ha).1.2
  change c*(1-exp (-6*(b-a)))≤v x b;nlinarith [mul_nonneg (exp_pos (-6*(b-a))).le v0]
theorem positive_mass {x:E} (hx:x∈box) {a b:ℝ} (ha:0≤a) (ab:a≤b):
    exp (-4*(b-a))*m x a≤m x b:=by
  simpa using compare_lower (c:=0) (k:=-4) ab (fun t ht=>(real_jets hx (ha.trans ht.1)).1) (by
    intro t ht;have p:=physical hx (ha.trans ht.1);nlinarith [mul_nonneg (show 0≤m x t from p.1.1) (sub_nonneg.mpr (show v x t≤1 from p.2.2))])
theorem mass_decay {x:E} (hx:x∈box) {a b δ:ℝ} (ha:0≤a) (ab:a≤b) (h:∀t∈Icc a b,δ≤v x t):
    m x b≤exp (-4*δ*(b-a))*m x a:=by
  simpa using compare (c:=0) (k:=-4*δ) ab (fun t ht=>(real_jets hx (ha.trans ht.1)).1) (by
    intro t ht;have p:=physical hx (ha.trans ht.1);nlinarith [mul_nonneg (show 0≤m x t from p.1.1) (sub_nonneg.mpr (h t ht))])
theorem escape {x:E} (hx:x∈box) (w:x.2≤12-x.1) {t:ℝ} (ht:0≤t):
    12-m x t≤exp (48*t)*(12-x.1):=by
  have D (s:ℝ) (hs:s∈Icc 0 t):HasDerivAt (fun u=>12-m x u) (4*m x s*v x s) s:=by
    simpa [mul_assoc] using (real_jets hx hs.1).1.const_sub 12
  have q:=compare (k:=48) (c:=0) ht D (by
    intro s hs;have d:=physical hx hs.1;have c:=wedge hx w hs.1
    nlinarith [mul_nonneg (show 0≤v x s from d.1.2) (sub_nonneg.mpr (show m x s≤12 from d.2.1))])
  simpa [m,flow.start x (box_region hx)] using q
theorem decay_kernel {a k:ℝ} (p:k<0):Tendsto (fun t:ℝ=>exp (k*(t-a))) atTop (𝓝 0):=by
  apply tendsto_exp_atBot.comp
  exact (tendsto_atTop_add_const_right atTop (-a) tendsto_id).const_mul_atTop_of_neg p
theorem mass_UV {x:E} (h:x∈box) (hh:x.1<12):Tendsto (m x) atTop (𝓝 0):=by
  have s:m x 0=x.1:=congrArg Prod.fst (flow.start x (box_region h))
  let δ:=(12-x.1)/18*(1-exp (-6))
  have p:0<δ:=by apply mul_pos (by linarith) (sub_pos.mpr (exp_lt_one_iff.mpr (by norm_num)))
  have lo (t:ℝ) (ht:1≤t):δ≤v x t:=by
    have e:=slope_floor h (a:=0) (b:=t) le_rfl (by linarith);rw [s,sub_zero] at e
    apply le_trans _ e;apply mul_le_mul_of_nonneg_left _ (by linarith);gcongr;linarith
  apply squeeze_zero' (eventually_atTop.2 ⟨0,fun t ht=>(physical h ht).1.1⟩)
    (eventually_atTop.2 ⟨1,fun t ht=>mass_decay h (a:=1) (by norm_num) ht (fun s hs=>lo s hs.1)⟩)
  simpa using (decay_kernel (a:=1) (k:=-4*δ) (by linarith)).mul_const (m x 1)
#print axioms slope_floor
#print axioms escape
#print axioms mass_UV
end AdS5CFT4.Gauge.MagneticWall.Flow
