import AdS5CFT4.Moduli.D3GlobalProfile
/-! # Nonextremal hyperbolic AdS₅ replica and its actual smooth period
The mass is determined by the bolt; the allowed bolt radius by smoothness
at period β=2πn. A positive n is not restricted to integer covers. -/
open Real Filter Set MeasureTheory
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.ReplicaBlackHole
def H (n : ℝ) := (1+√(1+8*n^2))/(4*n)
def mass (h : ℝ) := h^2*(h^2-1)
def f (m r : ℝ) := r^2-1-m/r^2
def fd (m r : ℝ) := 2*r+2*m/r^3
def fdd (m r : ℝ) := 2-6*m/r^4
theorem f_der {r : ℝ} (h : 0<r) (m : ℝ) : HasDerivAt (f m) (fd m r) r := by
  have D:=AdS5CFT4.Moduli.Global.dF 1 m h
  have E (v : ℝ) : f m v=AdS5CFT4.Moduli.Global.F 1 m v-2 := by simp [f,AdS5CFT4.Moduli.Global.F];ring
  rw [funext E];simpa [fd,AdS5CFT4.Moduli.Global.FD] using D.sub_const 2
theorem fd_der {r : ℝ} (h : 0<r) (m : ℝ) : HasDerivAt (fd m) (fdd m r) r := by
  have E : fd m = AdS5CFT4.Moduli.Global.FD 1 m := by ext t;simp [fd,AdS5CFT4.Moduli.Global.FD]
  rw [E];simpa [fdd,AdS5CFT4.Moduli.Global.FDD] using AdS5CFT4.Moduli.Global.ddF 1 m h
theorem hpos {n : ℝ} (n0 : 0<n) : 0<H n := by unfold H;positivity
theorem smooth_eq {n : ℝ} (n0 : 0<n) : n*(2*(H n)^2-1)=H n := by
  have S:=sq_sqrt (show 0≤1+8*n^2 by positivity);unfold H;field_simp [n0.ne'];rw [show n^2*8=8*n^2 by ring];nlinarith only [S]
theorem nonextreme {n : ℝ} (h : 0<n) : 0<2*(H n)^2-1 := pos_of_mul_pos_right (by rw [smooth_eq h];exact hpos h) h.le
theorem one : H 1=1 := by norm_num [H,show √(9:ℝ)=3 by norm_num]
theorem dH : HasDerivAt H (-(1/3:ℝ)) 1 := by
  have S:=(((hasDerivAt_id' (1:ℝ)).pow 2).const_mul 8).const_add 1
  have d:=((S.sqrt (by norm_num)).const_add 1).div ((hasDerivAt_id' (1:ℝ)).const_mul 4) (by norm_num)
  apply d.congr_deriv;norm_num [Pi.pow_apply,show √(9:ℝ)=3 by norm_num]
theorem factor {r : ℝ} (r0 : 0<r) (h : ℝ) : f (mass h) r=(r-h)*(r+h)*(r^2+h^2-1)/r^2 := by
  unfold f mass;field_simp [r0.ne'];ring
theorem exterior {n r : ℝ} (n0 : 0<n) (R : H n<r) : 0<f (mass (H n)) r := by
  have h:=hpos n0;have r0:=h.trans R;rw [factor r0]
  have P : 0<r^2+(H n)^2-1 := by nlinarith [nonextreme n0,sq_lt_sq' (by linarith : -r<H n) R]
  exact div_pos (mul_pos (mul_pos (sub_pos.mpr R) (add_pos r0 h)) P) (sq_pos_of_pos r0)
def Q (h s : ℝ) := ((h+s^2)+h)*((h+s^2)^2+h^2-1)/(h+s^2)^2
theorem qprop {n : ℝ} (n0 : 0<n) (s : ℝ) : 0<Q (H n) s ∧
    f (mass (H n)) (H n+s^2)=s^2*Q (H n) s := by
  have h:=hpos n0;have P : H n≤H n+s^2 := by linarith [sq_nonneg s]
  have G : 0<(H n+s^2)^2+(H n)^2-1 := by
    have :=sq_le_sq' (show -(H n+s^2)≤H n by linarith) P;nlinarith only [this,nonextreme n0]
  constructor
  · unfold Q;positivity
  · rw [factor (by positivity)];unfold Q;ring
theorem qzero {n : ℝ} (n0 : 0<n) : Q (H n) 0=2/n := by
  simp [Q];have h:=hpos n0;field_simp [n0.ne',h.ne'];nlinarith [congrArg (fun x : ℝ ↦x*(H n)) (smooth_eq n0)]
def proper (n s : ℝ) := ∫t in (0:ℝ)..s,√((2*t)^2/f (mass (H n)) (H n+t^2))
def circle (n s : ℝ) := (2*π*n)*√(f (mass (H n)) (H n+s^2))
theorem no_cone {n : ℝ} (n0 : 0<n) :
    Tendsto (fun s ↦circle n s/proper n s) (𝓝[>] (0:ℝ)) (𝓝 (2*π)) := by
  have h:=hpos n0
  have Z : Continuous (fun s : ℝ ↦ H n+s^2) := continuous_const.add (continuous_id.pow 2)
  have q : Continuous (Q (H n)) := ((Z.add continuous_const).mul (((Z.pow 2).add continuous_const).sub continuous_const)).div (Z.pow 2) (fun s ↦pow_ne_zero 2 (show H n+s^2≠0 by positivity))
  have v : Continuous (fun t ↦2/√(Q (H n) t)) :=
    continuous_const.div q.sqrt (fun t ↦(sqrt_pos.mpr (qprop n0 t).1).ne')
  have D:=(intervalIntegral.integral_hasDerivAt_right (a:=0) (b:=0) (v.intervalIntegrable _ _)
    v.aestronglyMeasurable.stronglyMeasurableAtFilter v.continuousAt).tendsto_slope_zero_right
  have P : Tendsto (fun s ↦proper n s/s) (𝓝[>] (0:ℝ)) (𝓝 (2/√(Q (H n) 0))) := by
    apply D.congr';filter_upwards [self_mem_nhdsWithin] with s hs
    change 0<s at hs
    have E : proper n s=∫t in (0:ℝ)..s,2/√(Q (H n) t) := by
      apply intervalIntegral.integral_congr_Ioo_of_le hs.le;intro t ht;dsimp only
      have qt:=(qprop n0 t).1
      rw [(qprop n0 t).2];apply (sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
      rw [div_pow,sq_sqrt (qprop n0 t).1.le];field_simp [ht.1.ne',(qprop n0 t).1.ne'] <;> ring
    simp [E,div_eq_inv_mul]
  have T:=((q.sqrt.continuousAt (x:=0)).tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi 0))).const_mul (2*π*n)
  have V:=T.div P (by have := (qprop n0 0).1;positivity)
  have E : (2*π*n)*√(Q (H n) 0)/(2/√(Q (H n) 0))=2*π := by
    rw [div_div_eq_mul_div,mul_assoc,←sq,sq_sqrt (qprop n0 0).1.le,qzero n0];field_simp
  rw [E] at V;apply V.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  change 0<s at hs;simp only [Pi.div_apply,circle,(qprop n0 s).2,sqrt_mul (sq_nonneg _),sqrt_sq hs.le]
  field_simp [hs.ne'] <;> ring
#print axioms dH
#print axioms no_cone
end AdS5CFT4.Localization.ReplicaBlackHole

