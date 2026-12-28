import AdS5CFT4.Gauge.ChaosStarNormal
/-! # Bounded inverse for the regular-singular D3 horizon and boundary
The same weighted primitive works on a *fixed* half-interval at both ends.
For t y'+m y=tF, with bounded y at 0, y=t∫₀¹v^(m−1)F(tv)dv.
An exponential norm makes regular coefficient perturbations small without
shrinking the physical radial overlap. No denominator in frequency is
introduced at the first Matsubara point. -/
noncomputable section
namespace AdS5CFT4.Gauge.Chaos.Euler
open Real Complex Set Filter MeasureTheory
open AdS5CFT4.Gauge.BulkSound
open AdS5CFT4.Gauge.ShearVolterra (Seg clip)
open AdS5CFT4.Gauge.VectorShear (left)
open scoped Topology
def mean (n:ℕ):EndS:=avgL.comp (((ContinuousLinearMap.mul ℂ CS) (tM^n)).comp (ContinuousMap.compCLM ℂ ℂ Lpath))
def W (s:ℝ):S:=⟨fun x=>((Real.exp (-s*(x:ℝ)):ℝ):ℂ),by fun_prop⟩
def mulOp (A:S):EndS:=(ContinuousLinearMap.mul ℂ S) A
def damp (n:ℕ) (s:ℝ):EndS:=(mulOp (W s)).comp ((mean n).comp (mulOp (W (-s))))
def prim (n:ℕ) (s:ℝ):EndS:=(mulOp xM).comp (damp n s)
def ev (X:S) (x:Seg) (t:ℝ):=X (left x (clip t))
def kern (s:ℝ) (x:Seg) (t:ℝ):=Real.exp (-s*(x:ℝ)*(1-t))
theorem damp_eq (n:ℕ) (s:ℝ) (Y:S) (x:Seg):damp n s Y x=∫t in (0:ℝ)..1,(kern s x t:ℂ)*(t:ℂ)^n*ev Y x t:=by
  change (Real.exp (-s*(x:ℝ)):ℂ)*(∫t in (0:ℝ)..1,((clip t:ℝ):ℂ)^n*
    ((Real.exp (-(-s)*(left x (clip t):ℝ)):ℂ)*ev Y x t))=_
  rw [←intervalIntegral.integral_const_mul];apply intervalIntegral.integral_congr;intro t ht
  rw [uIcc_of_le zero_le_one] at ht
  have v:(clip t:ℝ)=t:=congrArg Subtype.val (projIcc_of_mem zero_le_one ht)
  have l:(left x (clip t):ℝ)=(x:ℝ)*t:=by simp [left,v]
  have E:(Real.exp (-s*(x:ℝ)):ℂ)*(Real.exp (-(-s)*((x:ℝ)*t)):ℂ)=kern s x t:=by
    rw [←Complex.ofReal_mul,←Real.exp_add];unfold kern;congr 2;ring
  dsimp only;rw [l,v,←E];ring
theorem kerbound {s:ℝ} (hs:0≤s) (x:Seg) {t:ℝ} (ht:t∈Ioc (0:ℝ) 1):0<kern s x t ∧ kern s x t≤1:=by
  refine ⟨Real.exp_pos _,Real.exp_le_one_iff.mpr ?_⟩
  have h:=x.property.1;have l:=sub_nonneg.mpr ht.2;apply mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) h) l
theorem valbound (s:ℝ) (n:ℕ) (X:S) (x:Seg) {t:ℝ} (ht:t∈Ioc (0:ℝ) 1):
    ‖(kern s x t:ℂ)*(t:ℂ)^n*ev X x t‖≤kern s x t*‖X‖:=by
  simp only [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (show 0<kern s x t from Real.exp_pos _),abs_of_pos ht.1]
  exact mul_le_mul ((mul_le_mul_of_nonneg_left (pow_le_one₀ ht.1.le ht.2) (Real.exp_pos _).le).trans_eq (mul_one _)) (X.norm_coe_le_norm _) (norm_nonneg _) (Real.exp_pos _).le
theorem damp_bound (n:ℕ) {s:ℝ} (p:0<s) (X:S):‖damp n s X‖≤‖X‖:=by
  apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr;intro x;rw [damp_eq]
  apply (intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=1) (C:=‖X‖) ?_).trans_eq (by norm_num)
  intro t ht;rw [uIoc_of_le zero_le_one] at ht
  exact (valbound s n X x ht).trans ((mul_le_mul_of_nonneg_right (kerbound p.le x ht).2 (norm_nonneg _)).trans_eq (one_mul _))
theorem weighted_mass {s:ℝ} (p:0<s) (x:Seg): (x:ℝ)*(∫t in (0:ℝ)..1,kern s x t)≤1/s:=by
  have D (t:ℝ):HasDerivAt (fun z:ℝ=>kern s x z/s) ((x:ℝ)*kern s x t) t:=by
    have H:=(((hasDerivAt_const t (1:ℝ)).fun_sub (hasDerivAt_id' t)).const_mul (-s*(x:ℝ))).exp.div_const s
    apply H.congr_deriv;unfold kern;field_simp [p.ne'];ring
  have c:Continuous (kern s x):=by unfold kern;fun_prop
  have I:=intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=1) (fun t _=>D t)
    ((continuous_const.mul c).intervalIntegrable 0 1)
  rw [intervalIntegral.integral_const_mul] at I
  rw [I];dsimp [kern];simp only [sub_self,mul_zero,Real.exp_zero];linarith [div_nonneg (Real.exp_pos (-s*(x:ℝ)*(1-0))).le p.le]
theorem prim_bound (n:ℕ) {s:ℝ} (p:0<s) (X:S):‖prim n s X‖≤(1/s)*‖X‖:=by
  apply (ContinuousMap.norm_le _ (by positivity)).mpr;intro x
  change ‖((x:ℝ):ℂ)*damp n s X x‖≤_
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg x.property.1,damp_eq]
  have c:Continuous (kern s x):=by unfold kern;fun_prop
  have B:=intervalIntegral.norm_integral_le_of_norm_le (μ:=volume) (f:=fun t:ℝ=>(kern s x t:ℂ)*(t:ℂ)^n*ev X x t) zero_le_one (.of_forall (fun _ h=>valbound s n X x h)) ((c.mul_const ‖X‖).intervalIntegrable 0 1)
  rw [intervalIntegral.integral_mul_const] at B
  exact (mul_le_mul_of_nonneg_left B x.property.1).trans (by rw [←mul_assoc];exact mul_le_mul_of_nonneg_right (weighted_mass p x) (norm_nonneg _))
#print axioms prim_bound
end AdS5CFT4.Gauge.Chaos.Euler
