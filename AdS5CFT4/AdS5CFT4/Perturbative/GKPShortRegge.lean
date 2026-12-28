import AdS5CFT4.Perturbative.GKPShortIntegrals
/-! # Short folded string Regge slope and first curvature correction.
T=√λ is the already independently normalized string tension parameter.
The exact classical Noether energy and spin satisfy E²/(2TS)→1 and
(E²−2TS)/S²→3/2 as q→0+. This is a classical family statement, not the
fixed-quantum-number Konishi spectrum or a proof of GS quantization. -/
noncomputable section
namespace AdS5CFT4.Perturbative.GKP.Short
open Real Set MeasureTheory Filter
open scoped Topology Interval
def A (q:ℝ):ℝ:=2/π*(I0 q/q)
def B (q:ℝ):ℝ:=2/π*(I2 q/q^3)
def rightZero:Filter ℝ:=𝓝[>] (0:ℝ)
theorem A_error {q:ℝ} (Q:0<q):
    0≤(A q-1)/q^2+1/4∧(A q-1)/q^2+1/4≤3*q^2/8:=by
  have H:=actual_I0_error Q
  have E:(A q-1)/q^2+1/4=(2/π*(I0 q/q-(π/2-π*q^2/8)))/q^2:=by
    unfold A
    field_simp [Q.ne',pi_ne_zero] <;>ring
  rw [E]
  refine ⟨by positivity [H.1],?_⟩
  apply (div_le_iff₀ (sq_pos_of_pos Q)).mpr
  calc
    _≤2/π*(3*π*q^4/16):=mul_le_mul_of_nonneg_left H.2 (by positivity)
    _=_:=by field_simp [pi_ne_zero];ring
theorem B_error {q:ℝ} (Q:0<q):
    0≤(B q-1/2)/q^2+3/16∧(B q-1/2)/q^2+3/16≤3*q^2/8:=by
  have H:=actual_I2_error Q
  have E:(B q-1/2)/q^2+3/16=(2/π*(I2 q/q^3-(π/4-3*π*q^2/32)))/q^2:=by
    unfold B
    field_simp [Q.ne',pi_ne_zero] <;>ring
  rw [E]
  refine ⟨by positivity [H.1],?_⟩
  apply (div_le_iff₀ (sq_pos_of_pos Q)).mpr
  calc
    _≤2/π*(3*π*q^4/16):=mul_le_mul_of_nonneg_left H.2 (by positivity)
    _=_:=by field_simp [pi_ne_zero];ring
theorem q_zero:Tendsto (fun q:ℝ=>q) rightZero (𝓝 0):=
    tendsto_id.mono_left nhdsWithin_le_nhds
theorem q_pos:∀ᶠ q in rightZero,0<q:=self_mem_nhdsWithin
theorem A_correction:Tendsto (fun q=>(A q-1)/q^2) rightZero (𝓝 (-1/4)):=by
  have U:Tendsto (fun q:ℝ=>3*q^2/8) rightZero (𝓝 0):=by
    simpa using (q_zero.pow 2).const_mul 3 |>.div_const 8
  have E:Tendsto (fun q=>(A q-1)/q^2+1/4) rightZero (𝓝 0):=by
    apply squeeze_zero' _ _ U
    · filter_upwards [q_pos] with q Q;exact (A_error Q).1
    · filter_upwards [q_pos] with q Q;exact (A_error Q).2
  have H:=E.sub_const (1/4)
  rw [show (0:ℝ)-1/4=(-1:ℝ)/4 by ring] at H
  exact H.congr' (Eventually.of_forall fun q=>by ring)
theorem B_correction:Tendsto (fun q=>(B q-1/2)/q^2) rightZero (𝓝 (-3/16)):=by
  have U:Tendsto (fun q:ℝ=>3*q^2/8) rightZero (𝓝 0):=by
    simpa using (q_zero.pow 2).const_mul 3 |>.div_const 8
  have E:Tendsto (fun q=>(B q-1/2)/q^2+3/16) rightZero (𝓝 0):=by
    apply squeeze_zero' _ _ U
    · filter_upwards [q_pos] with q Q;exact (B_error Q).1
    · filter_upwards [q_pos] with q Q;exact (B_error Q).2
  have H:=E.sub_const (3/16)
  rw [show (0:ℝ)-3/16=(-3:ℝ)/16 by ring] at H
  exact H.congr' (Eventually.of_forall fun q=>by ring)
theorem A_limit:Tendsto A rightZero (𝓝 1):=by
  have H:=(A_correction.mul (q_zero.pow 2)).add_const 1
  simp only [zero_pow (by norm_num:2≠0),mul_zero,zero_add] at H
  apply H.congr'
  filter_upwards [q_pos] with q Q
  field_simp [Q.ne'] <;>ring
theorem B_limit:Tendsto B rightZero (𝓝 (1/2)):=by
  have H:=(B_correction.mul (q_zero.pow 2)).add_const (1/2)
  simp only [zero_pow (by norm_num:2≠0),mul_zero,zero_add] at H
  apply H.congr'
  filter_upwards [q_pos] with q Q
  field_simp [Q.ne'] <;>ring
def esc (T q t:ℝ):ℝ:=energy T q t/(T*q)
def ssc (T q t:ℝ):ℝ:=spin T q t/(T*q^2)
theorem actual_E_scaled {T q:ℝ} (HT:T≠0) (Q:0<q) (t:ℝ):
    esc T q t=A q+q^2*B q:=by
  unfold esc A B
  rw [(measured T Q t).1]
  field_simp [HT,Q.ne',pi_ne_zero] <;>ring
theorem ratio_short {q:ℝ} (Q:0<q):q*ratio q=Real.sqrt (1+q^2):=by
  have E:(q*ratio q)^2=1+q^2:=by
    rw [mul_pow,ratio_sq]
    field_simp [Q.ne'] <;>ring
  have N:0≤q*ratio q:=by unfold ratio;positivity
  rw [←E,Real.sqrt_sq_eq_abs,abs_of_nonneg N]
theorem actual_S_scaled {T q:ℝ} (HT:T≠0) (Q:0<q) (t:ℝ):
    ssc T q t=Real.sqrt (1+q^2)*B q:=by
  unfold ssc B
  rw [(measured T Q t).2,←ratio_short Q]
  field_simp [HT,Q.ne',pi_ne_zero] <;>ring
theorem root_limit:Tendsto (fun q:ℝ=>Real.sqrt (1+q^2)) rightZero (𝓝 1):=by
  simpa using ((q_zero.pow 2).const_add 1).sqrt
theorem root_correction:Tendsto (fun q:ℝ=>(Real.sqrt (1+q^2)-1)/q^2) rightZero (𝓝 (1/2)):=by
  have H:=((root_limit.add_const 1).inv₀ (by norm_num: (1:ℝ)+1≠0))
  rw [show ((1:ℝ)+1)⁻¹=1/2 by norm_num] at H
  apply H.congr'
  filter_upwards [q_pos] with q Q
  have R:0<Real.sqrt (1+q^2)+1:=by positivity
  field_simp [Q.ne',R.ne']
  nlinarith [Real.sq_sqrt (show 0≤1+q^2 by positivity)]
theorem E_limit {T:ℝ} (HT:T≠0) (t:ℝ):Tendsto (fun q=>esc T q t) rightZero (𝓝 1):=by
  have H:=A_limit.add ((q_zero.pow 2).mul B_limit)
  simp only [zero_pow (by norm_num:2≠0),zero_mul,add_zero] at H
  exact H.congr' (q_pos.mono fun q Q=>(actual_E_scaled HT Q t).symm)
theorem S_limit {T:ℝ} (HT:T≠0) (t:ℝ):Tendsto (fun q=>ssc T q t) rightZero (𝓝 (1/2)):=by
  have H:=root_limit.mul B_limit
  rw [one_mul] at H
  exact H.congr' (q_pos.mono fun q Q=>(actual_S_scaled HT Q t).symm)
theorem E_correction {T:ℝ} (HT:T≠0) (t:ℝ):
    Tendsto (fun q=>(esc T q t-1)/q^2) rightZero (𝓝 (1/4)):=by
  have H:=A_correction.add B_limit
  rw [show (-1:ℝ)/4+1/2=1/4 by ring] at H
  apply H.congr'
  filter_upwards [q_pos] with q Q
  rw [actual_E_scaled HT Q t]
  field_simp [Q.ne'] <;>ring
theorem S_correction {T:ℝ} (HT:T≠0) (t:ℝ):
    Tendsto (fun q=>(ssc T q t-1/2)/q^2) rightZero (𝓝 (1/16)):=by
  have H:=(root_correction.mul B_limit).add B_correction
  rw [show (1/2:ℝ)*(1/2)+(-3/16)=1/16 by ring] at H
  apply H.congr'
  filter_upwards [q_pos] with q Q
  rw [actual_S_scaled HT Q t]
  field_simp [Q.ne'] <;>ring
theorem classical_short_Regge {T:ℝ} (HT:0<T) (t:ℝ):
    Tendsto (fun q=>energy T q t^2/(2*T*spin T q t)) rightZero (𝓝 1)∧
    Tendsto (fun q=>(energy T q t^2-2*T*spin T q t)/(spin T q t)^2) rightZero (𝓝 (3/2)):=by
  have E:=E_limit HT.ne' t
  have S:=S_limit HT.ne' t
  have EP:=E_correction HT.ne' t
  have SP:=S_correction HT.ne' t
  have F:∀ᶠ q in rightZero,0<q∧0<ssc T q t:=q_pos.and (S.eventually_const_lt (by norm_num:(0:ℝ)<1/2))
  constructor
  · have H:=(E.pow 2).div (S.const_mul 2) (by norm_num)
    rw [show (1:ℝ)^2/(2*(1/2))=1 by norm_num] at H
    apply H.congr'
    filter_upwards [F] with q Q
    change (esc T q t)^2/(2*ssc T q t)=energy T q t^2/(2*T*spin T q t)
    unfold ssc at Q
    unfold esc ssc
    field_simp [HT.ne',Q.1.ne',show spin T q t≠0 by intro W;rw [W,zero_div] at Q;exact (lt_irrefl _) Q.2] <;>ring
  · have H:=((EP.mul (E.add_const 1)).sub (SP.const_mul 2)).div (S.pow 2) (by norm_num)
    rw [show ((1/4:ℝ)*(1+1)-2*(1/16))/(1/2)^2=3/2 by norm_num] at H
    apply H.congr'
    filter_upwards [F] with q Q
    change (((esc T q t-1)/q^2)*(esc T q t+1)-2*((ssc T q t-1/2)/q^2))/(ssc T q t)^2=
      (energy T q t^2-2*T*spin T q t)/(spin T q t)^2
    unfold ssc at Q
    unfold esc ssc
    field_simp [HT.ne',Q.1.ne',show spin T q t≠0 by intro W;rw [W,zero_div] at Q;exact (lt_irrefl _) Q.2] <;>ring
end AdS5CFT4.Perturbative.GKP.Short
#print axioms AdS5CFT4.Perturbative.GKP.Short.classical_short_Regge
