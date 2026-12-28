import AdS5CFT4.SUSY.StringFlatThreshold

/-! # Weak continuum limit of the actual AdS pole lattice
The shift +2 is fixed by s_n=4+2n, not silently replaced by a grid
starting at zero. A continuously varying weight F(t,h) can depend on
the inverse scaling h as well as the pole position t. The result tests
against arbitrary continuous functions, not just polynomial moments. -/
open Real Filter Set Finset MeasureTheory
open scoped Topology Interval
noncomputable section
namespace AdS5CFT4.SUSY.StringFlat

def mesh (N k:ℕ):ℝ:=k/N
def tag (N k:ℕ):ℝ:=((k:ℝ)+2)/N
def meshRead (F:ℝ×ℝ→ℂ)(N:ℕ):ℂ:=
  ∑ k∈range N,((1/(N:ℝ):ℝ):ℂ)*F (tag N k,1/(N:ℝ))

theorem width {N:ℕ}(H:0<N)(k:ℕ):mesh N (k+1)-mesh N k=1/(N:ℝ):=by
  unfold mesh;push_cast;ring

theorem mesh_tendsto {F:ℝ×ℝ→ℂ}(C:Continuous F):
    Tendsto (meshRead F) atTop (𝓝 (∫x in (0:ℝ)..1,F (x,0))):=by
  let S:Set (ℝ×ℝ) := Set.Icc 0 3 ×ˢ Set.Icc 0 1
  have comp:IsCompact S:=isCompact_Icc.prod isCompact_Icc
  have fcont:Continuous (fun x:ℝ↦F (x,0)):=by fun_prop
  apply Metric.tendsto_nhds.mpr;intro ε e
  obtain ⟨δ,d,Hδ⟩:=Metric.uniformContinuousOn_iff.mp (comp.uniformContinuousOn_of_continuous C.continuousOn) (ε/2) (half_pos e)
  have tiny:∀ᶠ N:ℕ in atTop,2*(1/(N:ℝ))<δ:=by
    have E:=((tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ)).const_mul 2)
    rw [mul_zero] at E;exact E.eventually (gt_mem_nhds d)
  filter_upwards [tiny,eventually_gt_atTop (0:ℕ)] with N K Np
  have n:0<(N:ℝ):=by exact_mod_cast Np
  have n1:1≤(N:ℝ):=by exact_mod_cast Np
  let A:=mesh N
  let q:ℕ→ℂ:=fun k↦F (tag N k,1/(N:ℝ))
  let I:ℕ→ℂ:=fun k↦∫x in A k..A (k+1),F (x,0)
  have w (k:ℕ):A (k+1)-A k=1/(N:ℝ):=width Np k
  have a (k:ℕ):A k≤A (k+1):=by linarith [w k,one_div_pos.mpr n]
  have bounds (k:ℕ)(hk:k<N){x:ℝ}(hx:x∈Ι (A k) (A (k+1))):
      ‖q k-F (x,0)‖≤ε/2:=by
    rw [uIoc_of_le (a k)] at hx
    have nk:(k:ℝ)+1≤N:=by exact_mod_cast hk
    have W:0≤A k ∧ A (k+1)≤1:=by
      dsimp [A,mesh];constructor
      · positivity
      · apply (div_le_iff₀ n).mpr;push_cast;linarith
    have tg:tag N k-A k=2*(1/(N:ℝ)):=by unfold tag;dsimp [A,mesh];ring
    have tinv:0<1/(N:ℝ):=one_div_pos.mpr n
    have tinv1:1/(N:ℝ)≤1:=by apply (div_le_iff₀ n).mpr;linarith
    have xunit:0≤x ∧ x≤1:=⟨W.1.trans hx.1.le,hx.2.trans W.2⟩
    have At:(tag N k, 1/(N:ℝ))∈S:=
      ⟨⟨by linarith [W.1],by linarith [W.2,w k]⟩,⟨tinv.le,tinv1⟩⟩
    have Xt:(x,(0:ℝ))∈S:=⟨⟨xunit.1,by linarith [xunit.2]⟩,⟨le_rfl,by norm_num⟩⟩
    have near:dist (tag N k,1/(N:ℝ)) (x,(0:ℝ))<δ:=by
      rw [Prod.dist_eq,max_lt_iff];simp only [Real.dist_eq,sub_zero];constructor
      · rw [abs_lt];constructor <;>linarith [hx.1,hx.2,w k]
      · rw [abs_of_pos tinv];linarith
    simpa only [q,dist_eq_norm] using (Hδ _ At _ Xt near).le
  have piece (k:ℕ)(hk:k<N):
      ‖((1/(N:ℝ):ℝ):ℂ)*q k-I k‖ ≤ (ε/2)*(1/(N:ℝ)):=by
    have D:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=A k) (b:=A (k+1)) (f:=fun x↦q k-F (x,0)) (fun _ h↦bounds k hk h)
    rw [abs_of_nonneg (sub_nonneg.mpr (a k)),w] at D
    dsimp only [I]
    rw [intervalIntegral.integral_sub intervalIntegrable_const (fcont.intervalIntegrable ..),
      intervalIntegral.integral_const,w,Complex.real_smul] at D
    exact D
  have E:∑k∈range N,I k=∫x in (0:ℝ)..1,F (x,0):=by
    dsimp [I];rw [intervalIntegral.sum_integral_adjacent_intervals (fun k _↦fcont.intervalIntegrable ..)]
    simp [A,mesh,n.ne']
  rw [dist_eq_norm,←E,meshRead,←sum_sub_distrib]
  have finalbound:‖∑k∈range N,(((1/(N:ℝ):ℝ):ℂ)*q k-I k)‖≤∑_k∈range N,(ε/2)*(1/(N:ℝ)):=
    (norm_sum_le ..).trans (sum_le_sum (fun k hk↦piece k (mem_range.mp hk)))
  refine finalbound.trans_lt ?_;simp only [sum_const,card_range,nsmul_eq_mul]
  field_simp; nlinarith [mul_pos e n]

#print axioms mesh_tendsto
end AdS5CFT4.SUSY.StringFlat
