import AdS5CFT4.Localization.WilsonBoundaryStrongScale
/-! A genuine uniform integrable majorant on the moving half-line.
Jordan's two-sided sine bounds are used before removing the
endpoint. The logarithmic remainder is at worst O(sqrt v),
which is enough for integrability of the original rational row. -/
noncomputable section
open Real Complex Set MeasureTheory Filter
open scoped Topology
namespace AdS5CFT4.Localization.BoundaryDressing

def dominant(a v:ℝ):ℝ:= (Ioc 0 1).indicator (fun _=>4/(π^2*a)) v+
  (Ioi 1).indicator (fun v=>4*a*π^2*v^(-3/2:ℝ)) v

lemma dom_integrable(a:ℝ):Integrable (dominant a):=by
  unfold dominant
  apply Integrable.add
  · change Integrable ((Ioc (0:ℝ) 1).indicator (fun _=>4/(π^2*a))) volume
    rw [integrable_indicator_iff measurableSet_Ioc]
    exact integrableOn_const (by simp [Real.volume_Ioc])
  · change Integrable ((Ioi (1:ℝ)).indicator (fun v=>4*a*π^2*v^(-3/2:ℝ))) volume
    rw [integrable_indicator_iff measurableSet_Ioi]
    exact (integrableOn_Ioi_rpow_of_lt (by norm_num : (-3/2:ℝ)< -1) zero_lt_one).const_mul _

lemma log_sqrt_bound{v:ℝ}(V:0≤v):Real.log (1+v)≤2*Real.sqrt v:=by
  have H:=Real.sq_sqrt V
  have Q:1+v≤(1+Real.sqrt v)^2:=by nlinarith [Real.sqrt_nonneg v]
  calc
    _≤Real.log ((1+Real.sqrt v)^2):=Real.log_le_log (by positivity) Q
    _=2*Real.log (1+Real.sqrt v):=by rw [Real.log_pow];norm_num
    _≤2*Real.sqrt v:=by
      have J:=Real.log_le_sub_one_of_pos (show 0<1+Real.sqrt v by positivity)
      linarith

lemma arg_bounds{g v:ℝ}(G:0<g)(V:0<v)(H:v≤arcScale g*(π/2)):
    0≤arg g v ∧ 2/π*v≤arg g v ∧ arg g v≤v:=by
  have A:=arc_pos G
  have U:0≤v/arcScale g:=by positivity
  have J:v/arcScale g≤π/2:=(div_le_iff₀ A).mpr (by nlinarith)
  have L:=Real.mul_le_sin U J
  have R:=Real.sin_le U
  have K:=mul_le_mul_of_nonneg_left L A.le
  have M:=mul_le_mul_of_nonneg_left R A.le
  unfold arg
  have E:arcScale g*(2/π*(v/arcScale g))=2/π*v:=by field_simp [A.ne']
  have F:arcScale g*(v/arcScale g)=v:=by field_simp [A.ne']
  rw [E] at K
  rw [F] at M
  exact ⟨(by positivity:0≤2/π*v).trans K,K,M⟩

lemma B_bound {g a:ℝ}(G:0<g)(A:0<a)(T:a/4≤g):B (delta g a)≤2:=by
  have D:0<delta g a:=delta_pos G A
  have H:delta g a≤1:=by unfold delta;apply (div_le_one (by positivity)).mpr;linarith
  rw [B,Real.sqrt_le_iff]
  refine ⟨by norm_num,?_⟩
  nlinarith [pow_le_one₀ (n:=2) D.le H]

lemma core_bound{g a v:ℝ}(G:0<g)(A:0<a)(T:a/4≤g)(V:0<v)(J:v≤arcScale g*(π/2)):
    |scaledCore g a v|≤16*a*Real.sqrt v/(arg g v^2+(2*π*a)^2):=by
  have U:=arg_bounds G V J
  have H:|remLog (arg g v)|≤2*Real.sqrt v:=
    ((remLog_abs U.1).trans (log_sqrt_bound U.1)).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt U.2.2) (by norm_num))
  unfold scaledCore
  rw [abs_mul,abs_div,abs_of_nonneg (show 0≤4*a*B (delta g a) by unfold B;positivity),
      abs_of_pos (show 0<arg g v^2+(2*π*a)^2 by positivity)]
  rw [div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have E:4*a*B (delta g a)≤8*a:=by
    have H:=mul_le_mul_of_nonneg_left (B_bound G A T) (show 0≤4*a by positivity)
    linarith
  calc
    _≤(8*a)*(2*Real.sqrt v):=mul_le_mul E H (abs_nonneg _) (by positivity)
    _=_:=by ring

lemma sqrt_div_rpow{v:ℝ}(V:0<v):Real.sqrt v/v^2=v^(-3/2:ℝ):=by
  rw [Real.sqrt_eq_rpow,←Real.rpow_natCast,←Real.rpow_sub V]
  norm_num
lemma scaled_bound{g a v:ℝ}(G:0<g)(A:0<a)(T:a/4≤g)(V:0<v):
    ‖scaledRem g a v‖≤dominant a v:=by
  unfold scaledRem dominant
  by_cases J:v∈Ioc 0 (arcScale g*(π/2))
  · rw [indicator_of_mem J,Real.norm_eq_abs]
    apply (core_bound G A T V J.2).trans
    have U:=arg_bounds G V J.2
    by_cases W:v≤1
    · rw [indicator_of_mem (show v∈Ioc 0 1 from ⟨V,W⟩),indicator_of_notMem (show v∉Ioi 1 from not_lt.mpr W),add_zero]
      have D:0<(2*π*a)^2:=by positivity
      have E:(2*π*a)^2≤arg g v^2+(2*π*a)^2:=le_add_of_nonneg_left (sq_nonneg _)
      have H:Real.sqrt v≤1:=by simpa using Real.sqrt_le_sqrt W
      apply (div_le_div_of_nonneg_left (by positivity) D E).trans
      apply (div_le_div_of_nonneg_right (show 16*a*Real.sqrt v≤16*a*1 by gcongr) D.le).trans
      field_simp [A.ne',Real.pi_ne_zero]
      <;> ring <;> norm_num
    · rw [indicator_of_notMem (show v∉Ioc 0 1 from fun h=>W h.2),indicator_of_mem (show v∈Ioi 1 from lt_of_not_ge W),zero_add]
      have D:0<(2/π*v)^2:=by positivity
      have E:(2/π*v)^2≤arg g v^2+(2*π*a)^2:=by
        have H:=pow_le_pow_left₀ (show 0≤2/π*v by positivity) U.2.1 2
        linarith [sq_nonneg (2*π*a)]
      apply (div_le_div_of_nonneg_left (by positivity) D E).trans
      rw [show 16*a*Real.sqrt v/(2/π*v)^2=4*a*π^2*(Real.sqrt v/v^2) by field_simp [Real.pi_ne_zero,V.ne'];ring,
        sqrt_div_rpow V]
  · rw [indicator_of_notMem J,norm_zero]
    by_cases W:v≤1
    · rw [indicator_of_mem (show v∈Ioc 0 1 from ⟨V,W⟩),indicator_of_notMem (show v∉Ioi 1 from not_lt.mpr W),add_zero]
      positivity
    · rw [indicator_of_notMem (show v∉Ioc 0 1 from fun h=>W h.2),indicator_of_mem (show v∈Ioi 1 from lt_of_not_ge W),zero_add]
      positivity

#print axioms scaled_bound
#print axioms dom_integrable
end AdS5CFT4.Localization.BoundaryDressing
