import AdS5CFT4.Gauge.MagneticWallMetric
/-! # Integrable approach to both fixed metrics, not just limiting slopes
Forward: 1−v+m/3 has a strictly coercive decay once v≥1/2. Backward:
translate by one proper length, use the slope floor and the escape bound
to get v≥β(12−m) with β>0. Neither argument assumes the asymptotic series. -/
noncomputable section
namespace AdS5CFT4.Gauge.MagneticWall.Flow
open Real Set Filter
open scoped Topology
def defect (t:ℝ):=1-V0 t+M0 t/3
theorem uv_warps (t:ℝ):|A0 t-1|≤2*defect t ∧ |V0 t-1|≤defect t:=by
  let v:=V0 t;let m:=M0 t;have m0:0≤m:=(data.2.2 t).1.1.1;have m1:m≤12:=(data.2.2 t).1.2.1
  have v0:0≤v:=(data.2.2 t).1.1.2;have v1:v≤1:=(data.2.2 t).1.2.2
  let y:=sqrt (rad m v);have p:0≤y:=sqrt_nonneg _;have sq:y^2=6+3*v^2-m/4:=sq_sqrt (rad_pos (v:=v) m1).le
  have le:y≤3:=by nlinarith [mul_nonneg v0 (sub_nonneg.mpr v1)]
  change |-2*v+y-1|≤2*(1-v+m/3) ∧ |v-1|≤1-v+m/3
  rw [abs_le,abs_le];constructor <;>constructor <;>nlinarith [mul_nonneg p (sub_nonneg.mpr le),sq_nonneg (1-v)]
theorem uv_rate:∃a:ℝ,0≤a ∧ ∀t≥a,defect t≤exp (-(t-a))*defect a:=by
  have H:=vUV data.1 (show base.1<12 by rw [data.2.1];norm_num)
  obtain ⟨A,hA⟩:=eventually_atTop.1 (H.eventually (Ioi_mem_nhds (by norm_num:(1/2:ℝ)<1)))
  let a:=max A 0
  refine ⟨a,le_max_right ..,?_⟩;intro t ht
  have d (s:ℝ):HasDerivAt defect (-vEq (A0 s) (V0 s) (M0 s) + -4*M0 s*V0 s/3) s:=
    ((everywhere s).2.const_sub 1).fun_add ((everywhere s).1.div_const 3)
  have q:=compare (y:=defect) (c:=0) (k:=-1) ht (fun s _=>d s) (by
    intro s hs;have h:=data.2.2 s;have F:=(face (M0 s) (V0 s) h.1.1.1 h.1.2.1 h.1.1.2 h.1.2.2).2.2.2
    have v:1/2≤V0 s:=(hA s ((le_max_left ..).trans hs.1)).le
    change _≤vEq (A0 s) (V0 s) (M0 s) at F
    unfold defect;nlinarith [mul_nonneg (magnetic_positive s).le (sub_nonneg.mpr v),show V0 s≤1 from h.1.2.2])
  simpa using q
def β:ℝ:=(1-exp (-6))/18*exp (-48)
theorem βpos:0<β:=mul_pos (div_pos (sub_pos.mpr (exp_lt_one_iff.mpr (by norm_num))) (by norm_num)) (exp_pos _)
theorem global_floor (t:ℝ):β*(12-M0 t)≤V0 t:=by
  let s:=t-1;let y:=flow.atTime base s;have h:y∈box:=(data.2.2 s).1
  have y0:m y 0=y.1:=congrArg Prod.fst (flow.start _ (box_region h))
  have tr:flow.atTime y 1=flow.atTime base t:=by rw [translates (box_region data.1) s (box_region h),show s+1=t by dsimp [s];ring]
  have v1:v y 1=V0 t:=congrArg Prod.snd tr;have m1:m y 1=M0 t:=congrArg Prod.fst tr
  have a:=slope_floor h (a:=0) (b:=1) le_rfl (by norm_num);rw [y0,v1] at a
  have w:y.2≤12-y.1:=by have p:y.2+y.1≤12:=(data.2.2 s).2;linarith
  have b:=escape h w (t:=1) (by norm_num);rw [m1] at b
  norm_num only [sub_zero,mul_one] at a b
  have e:exp (-48)*(12-M0 t)≤12-y.1:=by
    rw [exp_neg,←div_eq_inv_mul];exact (div_le_iff₀ (exp_pos 48)).2 (by linarith [b])
  have f:=mul_le_mul_of_nonneg_left e (show 0≤(1-exp (-6))/18 by have q:=exp_le_one_iff.mpr (by norm_num:-(6:ℝ)≤0);linarith)
  unfold β;nlinarith
theorem ir_rate {t:ℝ} (ht:t≤0):12-M0 t≤6*exp (24*β*t):=by
  have z:M0 0=6:=by change (flow.atTime base 0).1=_;rw [flow.start _ (box_region data.1),data.2.1]
  have d (s:ℝ):HasDerivAt (fun u=>12-M0 u) (4*M0 s*V0 s) s:=by simpa [mul_assoc] using (everywhere s).1.const_sub 12
  have q:=compare_lower (y:=fun u=>12-M0 u) (c:=0) (k:=24*β) ht (fun s _=>d s) (by
    intro s hs;have g:6≤M0 s:=z.ge.trans (m_antitone (box_region data.1) hs.2)
    nlinarith [mul_nonneg (sub_nonneg.mpr g) (show 0≤V0 s from (data.2.2 s).1.1.2),global_floor s])
  rw [z] at q;norm_num at q
  have b:exp (-(24*β*t))*(12-M0 t)≤6:=by convert q using 2 <;>ring
  rw [exp_neg,←div_eq_inv_mul] at b;exact (div_le_iff₀ (exp_pos _)).mp b
theorem ir_warp (t:ℝ):|A0 t-sqrt 3|≤5*(12-M0 t):=by
  let m:=M0 t;let v:=V0 t;let y:=sqrt (rad m v)
  have b:0≤v:=(data.2.2 t).1.1.2;have d:v≤1:=(data.2.2 t).1.2.2;have w:v+m≤12:=(data.2.2 t).2
  have m1:m≤12:=(data.2.2 t).1.2.1;have sq:y^2=6+3*v^2-m/4:=sq_sqrt (rad_pos (v:=v) m1).le
  have s:(sqrt (3:ℝ))^2=3:=sq_sqrt (by norm_num);have n:=sqrt_nonneg (3:ℝ)
  have z:0≤y:=sqrt_nonneg _;have yb:y≥sqrt 3:=by nlinarith [sq_nonneg v]
  have s1:1≤sqrt (3:ℝ):=by nlinarith
  change |-2*v+y-sqrt 3|≤5*(12-m);rw [abs_le]
  constructor <;>nlinarith [mul_nonneg (sub_nonneg.mpr yb) (show 0≤y+sqrt 3-1 by linarith),mul_nonneg b (sub_nonneg.mpr d)]
#print axioms uv_rate
#print axioms global_floor
#print axioms ir_rate
end AdS5CFT4.Gauge.MagneticWall.Flow
