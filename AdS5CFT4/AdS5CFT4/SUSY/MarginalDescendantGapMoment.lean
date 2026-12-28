import AdS5CFT4.SUSY.MarginalDescendantComparison
/-! Physical inverse-gap moments for the actual scalar P² tower.
Each level has true cylinder energy Δ_b+2n by the conformal
translation algebra (physical input). Exact finitely many resonant
levels must be separated; convergence concerns the large n tail,
not the total sum over all conformal families or contact terms. -/
noncomputable section
namespace AdS5CFT4.SUSY.MarginalDescendant
open Real Filter
open scoped Topology

def towerGap(Δa Δb:ℝ)(n:ℕ):ℝ:=Δb+2*n-Δa
def familyMoment(Δa Δb:ℝ)(p n:ℕ):ℝ:=
 spectralWeight Δa Δb n/|towerGap Δa Δb n|^p
lemma spectralWeight_nonneg(Δa:ℝ){Δb:ℝ}(hΔ:1<Δb)(n:ℕ):
 0≤spectralWeight Δa Δb n:=by unfold spectralWeight;positivity [descDen_pos hΔ n]
lemma familyMoment_nonneg(Δa:ℝ){Δb:ℝ}(hΔ:1<Δb)(p n:ℕ):
 0≤familyMoment Δa Δb p n:=by
 unfold familyMoment;positivity [spectralWeight_nonneg Δa hΔ n]
lemma actual_tower_gap_eventual(Δa Δb:ℝ):
 ∀ᶠn:ℕ in atTop,(n:ℝ)+1≤towerGap Δa Δb n:=by
 have H:Tendsto (fun n:ℕ=>(n:ℝ)) atTop atTop:=tendsto_natCast_atTop_atTop
 filter_upwards [H.eventually_ge_atTop (Δa-Δb+1)] with n hn
 unfold towerGap;linarith

theorem actual_familyMoment_summable(Δa:ℝ){Δb:ℝ}(hΔ:1<Δb)(p:ℕ)(h:1<2*Δa+p-4):
 Summable (familyMoment Δa Δb p):=by
 have M:=actual_scaledWeight_summable Δa hΔ p h
 obtain ⟨N,H⟩:=eventually_atTop.1 (actual_tower_gap_eventual Δa Δb)
 have A:∀n:ℕ,familyMoment Δa Δb p (n+N)≤scaledWeight Δa Δb p (n+N):=by
   intro n
   have B:=H (n+N) (by omega)
   have C:0<((n+N:ℕ):ℝ)+1:=by positivity
   have D:0<towerGap Δa Δb (n+N):=C.trans_le B
   unfold familyMoment scaledWeight
   rw [abs_of_pos D]
   apply div_le_div_of_nonneg_left (spectralWeight_nonneg Δa hΔ _)
       (pow_pos C _)
   exact pow_le_pow_left₀ C.le B p
 exact (summable_nat_add_iff N).1
   (Summable.of_nonneg_of_le (fun n=>familyMoment_nonneg Δa hΔ p _) A ((summable_nat_add_iff N).2 M))

def actualTransitionMoment(Δa Δb:ℝ)(p:ℕ)(C:ℂ)(n:ℕ):ℝ:=
 Complex.normSq (rawDescIntegrated Δa Δb n C)/|towerGap Δa Δb n|^p

theorem actual_transition_moment_summable(Δa:ℝ){Δb:ℝ}(hΔ:1<Δb)(p:ℕ)
    (h:1<2*Δa+p-4)(C:ℂ):
 Summable (actualTransitionMoment Δa Δb p C):=by
 have B:actualTransitionMoment Δa Δb p C=(fun n=> (4*π^4*Complex.normSq C)*familyMoment Δa Δb p n):=by
   funext n
   unfold actualTransitionMoment familyMoment
   rw [actual_desc_weight Δa Δb hΔ n C]
   ring
 rw [B]
 exact (actual_familyMoment_summable Δa hΔ p h).mul_left _

theorem actual_FH_family_absolute(Δa:ℝ){Δb:ℝ}(hΔ:1<Δb)(h:2<Δa)(C:ℂ):
 Summable (fun n:ℕ=>‖Complex.normSq (rawDescIntegrated Δa Δb n C)/(Δa-(Δb+2*n))‖):=by
 have S:=actual_transition_moment_summable Δa hΔ 1 (by norm_num;linarith) C
 have B:actualTransitionMoment Δa Δb 1 C=
    (fun n:ℕ=>‖Complex.normSq (rawDescIntegrated Δa Δb n C)/(Δa-(Δb+2*n))‖):=by
   funext n
   unfold actualTransitionMoment
   rw [norm_div,Real.norm_of_nonneg (Complex.normSq_nonneg _),Real.norm_eq_abs,pow_one,
       show Δa-(Δb+2*(n:ℝ))= -towerGap Δa Δb n by unfold towerGap;ring,abs_neg]
 rwa [←B]
theorem actual_QGT_family_summable(Δa:ℝ){Δb:ℝ}(hΔ:1<Δb)(h:3/2<Δa)(C:ℂ):
 Summable (fun n:ℕ=>Complex.normSq (rawDescIntegrated Δa Δb n C)/(Δa-(Δb+2*n))^2):=by
 have S:=actual_transition_moment_summable Δa hΔ 2 (by norm_num;linarith) C
 have B:actualTransitionMoment Δa Δb 2 C=
    (fun n:ℕ=>Complex.normSq (rawDescIntegrated Δa Δb n C)/(Δa-(Δb+2*n))^2):=by
   funext n
   unfold actualTransitionMoment
   rw [sq_abs,show Δa-(Δb+2*(n:ℝ))= -towerGap Δa Δb n by unfold towerGap;ring,neg_sq]
 rwa [←B]
#print axioms actual_familyMoment_summable
#print axioms actual_FH_family_absolute
#print axioms actual_QGT_family_summable
end AdS5CFT4.SUSY.MarginalDescendant
