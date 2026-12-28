import AdS5CFT4.SUSY.LightconeFirstInverse
import AdS5CFT4.SUSY.HahnLongShifts

/-! # Dominated lightcone limit of the full two-dimensional contact inverse
Each member of the bivariate Newton basis has an actual U² log U
coefficient; both unbounded Mellin frequencies have been integrated.
The limit concerns fixed positive V, not a simultaneous Euclidean
coincidence limit and not an all-orders Lorentzian OPE theorem. -/
open Real Set MeasureTheory Filter
open scoped Topology
noncomputable section
namespace AdS5CFT4.SUSY.Lightcone
open BetaContour StrongIntegrated Schwinger AdS4CFT3.MellinContactDoubleFourier

def weightQ (n j:ℕ)(V y:ℝ):=powc V (P y-2)*outer n j y
def positiveRow (n j:ℕ)(V R y:ℝ):=weightQ n j V y*average n (energy y) R
def normalized (M:Amp)(V U:ℝ):=invM M U V/((U:ℂ)^2*(log U:ℂ))

theorem weighted_int (n j:ℕ){V:ℝ}(v:0<V):Integrable (weightQ n j V):=by
  let C:=‖(Gamma ((2+p₀+n)+(b₀+j)):ℂ)‖*(∫x,‖profile (2+p₀+n) (b₀+j) x‖)
  have B (y:ℝ):‖pair (2+p₀+n) (b₀+j) y‖≤C:=by
    rw [pair_ft (by positivity) (by positivity),norm_mul]
    exact mul_le_mul_of_nonneg_left (Real.norm_fourier_le_integral_norm _ y) (by positivity)
  have c:Continuous (weightQ n j V):=(Complex.continuous_exp.comp (continuous_const.mul
    (P_cont.sub continuous_const))).mul ((pair_cont (by norm_num) (by norm_num)).mul
      (pair_cont (by positivity) (by positivity)))
  apply (((pair_int (a:=2+p₀) (b:=b₀) (by norm_num) (by norm_num)).norm.mul_const C).const_mul
    (V^(p₀-2))).mono' c.aestronglyMeasurable
  filter_upwards with y;unfold weightQ outer;rw [norm_mul,norm_mul,pc_norm _ _ v]
  have p:(P y-2).re=p₀-2:=by simp [re_p]
  rw [p];change _≤V^(p₀-2)*(‖pair (2+p₀) b₀ y‖*C);gcongr;exact B y

theorem pos_meas (n j:ℕ){R V:ℝ}(r:0<R)(v:0<V):AEStronglyMeasurable (positiveRow n j V R) volume:=by
  let f:=fun s:ℝ×ℝ↦input (basis n j) s*powc (exp (-R)) (P s.2)*powc V (P s.1-2)
  have i:Integrable f (volume.prod volume):=inverse_int (base_domain n j) (exp_pos _) v
  apply ((i.integral_prod_left.const_mul (((exp (-2*R)*R:ℝ):ℂ)⁻¹)).aestronglyMeasurable).congr
  filter_upwards with y
  change (((exp (-2*R)*R:ℝ):ℂ)⁻¹)*(∫x,f (y,x))=_
  unfold f;rw [row n j R V y r];unfold positiveRow weightQ
  rw [←mul_assoc,inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (mul_pos (exp_pos _) r).ne'),one_mul]

theorem mass_limit (n j:ℕ){V:ℝ}(v:0<V):
    Tendsto (fun R↦∫y,positiveRow n j V R y) atTop
      (𝓝 (∫y,weightQ n j V y*(if n=0 then (1:ℂ) else 0))):=by
  let K:=∫x,env (2+p₀) x
  apply tendsto_integral_filter_of_dominated_convergence (fun y↦‖weightQ n j V y‖*K)
    ((eventually_gt_atTop (0:ℝ)).mono (fun R h↦pos_meas n j h v)) _
    ((weighted_int n j v).norm.mul_const K)
  · filter_upwards with y
    exact (average_limit n (z:=energy y) (by rw [cre];norm_num)).const_mul _
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with R h
    filter_upwards with y;unfold positiveRow;rw [norm_mul];apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    simpa only [K,cre] using average_bound n (z:=energy y) (by rw [cre];norm_num) h

theorem line_limit (n j:ℕ){V:ℝ}(v:0<V):Tendsto (normalized (basis n j) V) (𝓝[>] 0)
    (𝓝 (-(∫y,weightQ n j V y*(if n=0 then (1:ℂ) else 0)))):=by
  have T:Tendsto (fun U:ℝ↦ -log U) (𝓝[>] 0) atTop:=
    tendsto_neg_atBot_atTop.comp tendsto_log_nhdsGT_zero
  apply ((mass_limit n j v).neg.comp T).congr'
  filter_upwards [self_mem_nhdsWithin,T.eventually (eventually_gt_atTop (0:ℝ))] with U u r
  change 0<U at u;change 0< -log U at r
  let R:= -log U
  have e:exp (-R)=U:=by simp [R,exp_log u]
  have logu:log U= -R:=by simp [R]
  have I:=inverse_int (base_domain n j) (exp_pos (-R)) v
  have rep:invM (basis n j) U V=((exp (-2*R)*R:ℝ):ℂ)*(∫y,positiveRow n j V R y):=by
    rw [←e,invM,integral_prod _ I];simp_rw [row n j R V _ r];rw [integral_const_mul];rfl
  have sq:exp (-2*R)=U^2:=by rw [←e,pow_two,←exp_add];congr 1;ring
  unfold normalized;rw [rep,sq,logu]
  have rn:(R:ℂ)≠0:=Complex.ofReal_ne_zero.mpr r.ne'
  have un:(U:ℂ)≠0:=Complex.ofReal_ne_zero.mpr u.ne'
  change -(∫y,positiveRow n j V R y)=_
  push_cast;field_simp [un,rn]

#print axioms line_limit
end AdS5CFT4.SUSY.Lightcone
