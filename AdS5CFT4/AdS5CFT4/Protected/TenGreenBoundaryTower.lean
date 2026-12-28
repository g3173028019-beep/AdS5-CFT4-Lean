import AdS5CFT4.Protected.TenGreenProductTower
import AdS5CFT4.Protected.BulkSourceNormalization

/-! Every independently resolved 10d scalar Green coefficient has
the precise AdS5 normalizable boundary response. Compare against
the independently integrated unit Dirichlet kernel, not merely
the equality of its scaling dimension. No whole-tower boundary
limit interchange is asserted. -/
noncomputable section
namespace AdS5CFT4.Protected.TenGreen.Product
open Filter Set Real AdS5CFT4.Protected.Witten
open scoped Topology
def invariantNumerator(a x:E4)(ρ z:ℝ):ℝ:=dist a x^2+ρ^2+z^2
def ratioChart(a x:E4)(ρ z:ℝ):ℝ:=
  2*ρ/(invariantNumerator a x ρ z+
      Real.sqrt ((invariantNumerator a x ρ z)^2-(2*ρ*z)^2))
lemma stable_ratio (a x:E4){ρ z:ℝ}(hρ:0<ρ)(hz:0<z)(sep:a≠x∨ρ≠z):
    smallRoot (zeta a x ρ z)=z*ratioChart a x ρ z:=by
  let t:=zeta a x ρ z
  have ht:1<t:=zeta_gt_one a x hρ hz sep
  obtain ⟨hr,_,_⟩:=smallRoot_correct ht
  let A:=invariantNumerator a x ρ z
  let B:=2*ρ*z
  have hb:0<B:=by unfold B;positivity
  have ha:0<A:=by unfold A invariantNumerator;positivity
  have T:t=A/B:=rfl
  have hq:0≤t^2-1:=by nlinarith
  have eq:t^2-1=(A^2-B^2)/B^2:=by rw [T];field_simp [hb.ne'] <;>ring
  have Q:0≤A^2-B^2:=by
    rw [eq] at hq
    simpa using (le_div_iff₀ (sq_pos_of_pos hb)).mp hq
  have H:Real.sqrt (t^2-1)=Real.sqrt (A^2-B^2)/B:=by
    rw [eq,Real.sqrt_div Q,Real.sqrt_sq hb.le]
  have R:smallRoot t*(t+Real.sqrt (t^2-1))=1:=by
    unfold smallRoot;nlinarith [Real.sq_sqrt hq]
  have D:t+Real.sqrt (t^2-1)≠0:=by positivity
  have RR:smallRoot t=1/(t+Real.sqrt (t^2-1)):= (eq_div_iff D).2 R
  change smallRoot t=z*(2*ρ/(A+Real.sqrt (A^2-B^2)))
  rw [RR,H,T]
  have W:A+Real.sqrt (A^2-B^2)≠0:=by positivity
  unfold B
  field_simp [W,hρ.ne',hz.ne'] <;>ring
lemma ratio_zero (a x:E4){ρ:ℝ}(hρ:0<ρ):
    ratioChart a x ρ 0=ρ/(dist a x^2+ρ^2):=by
  have A:0<dist a x^2+ρ^2:=by positivity
  unfold ratioChart invariantNumerator
  simp only [zero_pow (by norm_num:2≠0),mul_zero,add_zero,sub_zero,Real.sqrt_sq A.le]
  rw [show dist a x^2+ρ^2+(dist a x^2+ρ^2)=2*(dist a x^2+ρ^2) by ring]
  field_simp [A.ne'] <;>ring
lemma ratio_cont (a x:E4){ρ:ℝ}(hρ:0<ρ):ContinuousAt (ratioChart a x ρ) 0:=by
  unfold ratioChart invariantNumerator
  have H:0<dist a x^2+ρ^2:=by positivity
  fun_prop (disch:=simp [Real.sqrt_sq H.le];positivity)
def regularBoundary (k:ℕ)(a x:E4)(ρ z:ℝ):ℝ:=
  ratioChart a x ρ z^(k+4)*
    (((k:ℝ)+3)-((k:ℝ)+1)*(z*ratioChart a x ρ z)^2)/
      (2*π^2*(1-(z*ratioChart a x ρ z)^2)^3)
lemma regular_boundary_cont (k:ℕ)(a x:E4){ρ:ℝ}(hρ:0<ρ):
    ContinuousAt (regularBoundary k a x ρ) 0:=by
  have H:=ratio_cont a x hρ
  have Q:ContinuousAt (fun z:ℝ=>z*ratioChart a x ρ z) 0:=continuousAt_id.mul H
  have N:ContinuousAt (fun z:ℝ=>((k:ℝ)+3)-((k:ℝ)+1)*(z*ratioChart a x ρ z)^2) 0:=
    continuousAt_const.sub (continuousAt_const.mul (Q.pow 2))
  have D:ContinuousAt (fun z:ℝ=>2*π^2*(1-(z*ratioChart a x ρ z)^2)^3) 0:=
    continuousAt_const.mul ((continuousAt_const.sub (Q.pow 2)).pow 3)
  exact ((H.pow (k+4)).mul N).div D (by simp [Real.pi_ne_zero])
theorem ordinary_boundary_leg (k:ℕ)(a x:E4){ρ:ℝ}(hρ:0<ρ):
    Tendsto (fun z:ℝ=>kernel5 k (smallRoot (zeta a x ρ z))/z^(k+4)) (𝓝[>] 0)
       (𝓝 (((k:ℝ)+3)/(2*π^2)*(ρ/(dist a x^2+ρ^2))^(k+4))):=by
  have H:regularBoundary k a x ρ 0=((k:ℝ)+3)/(2*π^2)*(ρ/(dist a x^2+ρ^2))^(k+4):=by
    unfold regularBoundary
    rw [ratio_zero a x hρ]
    simp only [zero_mul,zero_pow (by norm_num:2≠0),mul_zero,sub_zero,sub_self,one_pow,mul_one]
    ring
  have E:Tendsto (regularBoundary k a x ρ) (𝓝[>] 0) (𝓝 (regularBoundary k a x ρ 0)):=(regular_boundary_cont k a x hρ).tendsto.mono_left nhdsWithin_le_nhds
  rw [H] at E
  apply E.congr'
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Iio_mem_nhds hρ)] with z hz hj
  have hz':0<z:=hz
  rw [stable_ratio a x hρ hz' (Or.inr (ne_of_lt hj).symm)]
  unfold kernel5 regularBoundary
  rw [mul_pow]
  have K:z^(k+4)≠0:=pow_ne_zero _ hz'.ne'
  -- Cancel the external cutoff power; the regular expression has no singular denominator at z=0.
  simp only [div_eq_mul_inv,mul_inv_rev]
  field_simp [K] <;>ring
theorem actual_Dirichlet_leg (k:ℕ)(a x:E4){ρ:ℝ}(hρ:0<ρ):
    Tendsto (fun z:ℝ=>kernel5 k (smallRoot (zeta a x ρ z))/z^(k+4)) (𝓝[>] 0)
      (𝓝 ((kernelMass 4 ((k:ℝ)+4))⁻¹*scalarBulkKernel ((k:ℝ)+4) ρ a x/
        (2*((k:ℝ)+4)-4))):=by
  have hk:(0:ℝ)≤k:=by positivity
  have H:2<(k:ℝ)+4:=by linarith
  have D:2*((k:ℝ)+4)-4≠0:=by linarith
  have F:(kernelMass 4 ((k:ℝ)+4))⁻¹*scalarBulkKernel ((k:ℝ)+4) ρ a x/
        (2*((k:ℝ)+4)-4)=((k:ℝ)+3)/(2*π^2)*(ρ/(dist a x^2+ρ^2))^(k+4):=by
    rw [source_prefactor H,scalarBulkKernel]
    have E:(ρ/(dist a x^2+ρ^2))^((k:ℝ)+4)=(ρ/(dist a x^2+ρ^2))^(k+4):=by
      rw [show (k:ℝ)+4=((k+4:ℕ):ℝ) by push_cast;ring,Real.rpow_natCast]
    rw [E]
    field_simp [D,Real.pi_ne_zero]
    ring_nf
    have J:4+(k:ℝ)*2≠0:=by linarith
    field_simp [J] <;>ring
  rw [F]
  exact ordinary_boundary_leg k a x hρ
#print axioms actual_Dirichlet_leg
end AdS5CFT4.Protected.TenGreen.Product
