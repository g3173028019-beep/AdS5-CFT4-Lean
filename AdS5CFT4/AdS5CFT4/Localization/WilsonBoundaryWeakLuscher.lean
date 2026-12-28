import AdS5CFT4.Localization.WilsonBoundaryWeakMirrorWeight
import AdS5CFT4.Localization.WilsonBoundaryHarmonicLimit
/-! Actual all-charge weak-coupling limit of the source signed
zero-length Lüscher contribution, arXiv:1203.1913 (42)--(44).
The physical analytic sign of the square root is input. The
conditional leading series is charge-ordered; the remaining
series has a uniform absolutely summable bound. -/
noncomputable section
open Complex Real Filter Set MeasureTheory Finset
open scoped Topology ComplexConjugate
namespace AdS5CFT4.Localization.BoundaryDressing

def errorTerm(g φ:ℝ)(n:ℕ):ℝ:=harmonic (n+1) φ*(corrected g (n+1)-1)
def errorSum(g φ:ℝ):ℝ:=∑'n,errorTerm g φ n
def pref(φ θ:ℝ):ℝ:= -(Real.cos φ-Real.cos θ)/Real.sin φ
def sourceTerm(g φ:ℝ)(a:ℕ):ℝ:=
  (-1:ℝ)^a*Real.sin (a*φ)* (prop (g/a)*(a:ℝ)/rad (g/a)*signedF g a)
def sourcePartial(g φ θ:ℝ)(N:ℕ):ℝ:=pref φ θ*∑n∈Finset.range N,sourceTerm g φ (n+1)
def sourceEnergy(g φ θ:ℝ):ℝ:=pref φ θ*(4*g^2*commonF g)*(-φ/2+errorSum g φ)
def Btail:ℝ:=∑'n:ℕ,1/((n+1:ℕ):ℝ)^2

lemma harmonic_bound(a:ℕ)(φ:ℝ):|harmonic a φ|≤1/(a:ℝ):=by
  unfold harmonic
  rw [abs_div,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,show |(a:ℝ)|=(a:ℝ) from abs_of_nonneg (Nat.cast_nonneg a)]
  exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (Nat.cast_nonneg a)

lemma error_bound{g:ℝ}(G:0<g)(T:g≤1/20)(φ:ℝ)(n:ℕ):
    |errorTerm g φ n|≤(16+128*π^2)*g^2/((n+1:ℕ):ℝ)^2:=by
  unfold errorTerm
  rw [abs_mul]
  have A:0<(n+1:ℕ):=Nat.succ_pos _
  calc
    _≤(1/((n+1:ℕ):ℝ))*((16+128*π^2)*g^2/((n+1:ℕ):ℝ)):=
      mul_le_mul (harmonic_bound _ _) (corrected_error G T _ A) (abs_nonneg _) (by positivity)
    _=_:=by ring

lemma tail_summable:Summable (fun n:ℕ=>1/((n+1:ℕ):ℝ)^2):=
  (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.mpr (by decide:1<2))
lemma error_summable{g:ℝ}(G:0<g)(T:g≤1/20)(φ:ℝ):Summable (errorTerm g φ):=by
  apply Summable.of_norm_bounded (g:=fun n=>((16+128*π^2)*g^2)*(1/((n+1:ℕ):ℝ)^2)) (tail_summable.mul_left _)
  intro n
  simpa [Real.norm_eq_abs,div_eq_mul_inv] using error_bound G T φ n

lemma error_sum_bound{g:ℝ}(G:0<g)(T:g≤1/20)(φ:ℝ):|errorSum g φ|≤(16+128*π^2)*g^2*Btail:=by
  unfold errorSum Btail
  rw [←Real.norm_eq_abs,←tsum_mul_left]
  apply (norm_tsum_le_tsum_norm (error_summable G T φ).norm).trans
  exact ((error_summable G T φ).norm).tsum_le_tsum
    (fun n=>by simpa [Real.norm_eq_abs,div_eq_mul_inv] using error_bound G T φ n) (tail_summable.mul_left _)

lemma error_sum_limit(φ:ℝ):Tendsto (fun g:ℝ=>errorSum g φ) (𝓝[>] 0) (𝓝 0):=by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have C:Continuous (fun g:ℝ=>(16+128*π^2)*g^2*Btail):=by fun_prop
  have H:Tendsto (fun g:ℝ=>(16+128*π^2)*g^2*Btail) (𝓝[>] 0) (𝓝 0):=by
    simpa using (C.continuousAt.tendsto (x:=0)).mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds H
  · exact Eventually.of_forall (fun g=>norm_nonneg _)
  · have R:∀ᶠ g:ℝ in 𝓝[>] 0,g≤1/20:=(ge_mem_nhds (by norm_num: (0:ℝ)<1/20)).filter_mono nhdsWithin_le_nhds
    filter_upwards [R,self_mem_nhdsWithin] with g T G
    change ‖errorSum g φ-0‖≤_
    rw [sub_zero,Real.norm_eq_abs]
    exact error_sum_bound G T φ

lemma sourceTerm_split{g:ℝ}(G:0<g)(φ:ℝ)(n:ℕ):
    sourceTerm g φ (n+1)=(4*g^2*commonF g)*(harmonic (n+1) φ+errorTerm g φ n):=by
  unfold sourceTerm
  rw [source_factor G _ (Nat.succ_pos _)]
  unfold errorTerm harmonic
  ring

lemma sourcePartial_split{g:ℝ}(G:0<g)(φ θ:ℝ)(N:ℕ):
    sourcePartial g φ θ N=pref φ θ*(4*g^2*commonF g)*(harmonicPartial N φ+∑n∈Finset.range N,errorTerm g φ n):=by
  unfold sourcePartial harmonicPartial
  simp_rw [sourceTerm_split G,←Finset.mul_sum,Finset.sum_add_distrib]
  ring

theorem actual_ordered_energy{g φ:ℝ}(G:0<g)(T:g≤1/20)(P:0<φ)(Q:φ<π)(θ:ℝ):
    Tendsto (sourcePartial g φ θ) atTop (𝓝 (sourceEnergy g φ θ)):=by
  have H:=(harmonic_ordered_limit P Q).add ((error_summable G T φ).hasSum.tendsto_sum_nat)
  unfold sourceEnergy errorSum
  apply (H.const_mul (pref φ θ*(4*g^2*commonF g))).congr'
  exact Eventually.of_forall (fun n=>by rw [sourcePartial_split G])

theorem physical_weak_cusp{φ:ℝ}(P:0<φ)(Q:φ<π)(θ:ℝ):
    Tendsto (fun g:ℝ=>sourceEnergy g φ θ/g^2) (𝓝[>] 0)
      (𝓝 (2*φ*(Real.cos φ-Real.cos θ)/Real.sin φ)):=by
  have H:=((commonF_limit.const_mul 4).mul ((error_sum_limit φ).const_add (-φ/2))).const_mul (pref φ θ)
  have E:pref φ θ*(4*(1:ℝ)*(-φ/2+0))=2*φ*(Real.cos φ-Real.cos θ)/Real.sin φ:=by unfold pref;ring
  rw [E] at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with g G
  have G':0<g:=G
  unfold sourceEnergy
  field_simp [G'.ne']
  <;> ring

#print axioms actual_ordered_energy
#print axioms physical_weak_cusp
end AdS5CFT4.Localization.BoundaryDressing
