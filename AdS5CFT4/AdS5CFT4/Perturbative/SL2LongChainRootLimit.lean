import AdS5CFT4.Perturbative.SL2LongChainZeroPhase

/-! For one actual fixed positive Bethe quantum number, sufficiently
long chains have the genuine unique physical opposite pair. The
first finite-length correction follows from the exact small-p phase
slope, not a guessed replacement L→L+1. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BetheFiniteG
open Real Set Filter BES MagnonRep
open scoped Topology
set_option backward.isDefEq.respectTransparency false

def longRoot(g G:ℝ)(n L:ℕ)(p:ℝ):Prop:=
  p∈pairChart G ∧ 0<p ∧ countSL2 g L p=2*π*(n:ℝ) ∧ rootSL2 g L p

theorem eventually_long_root(g G:ℝ)(H:|g|≤G)(n:ℕ)(N:0<n):
    ∀ᶠ L:ℕ in atTop,∃! p,longRoot g G n L p:=by
  have R:=radius_pos ((abs_nonneg _).trans H)
  have T:∀ᶠ L:ℕ in atTop,capSL2 g+(2*π*(n:ℝ))/radius G<(L:ℝ):=
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop _)
  filter_upwards [T] with L Q
  have A:0≤(2*π*(n:ℝ))/radius G:=by positivity
  have K:capSL2 g<(L:ℝ):=by linarith
  have B:2*π*(n:ℝ)<((L:ℝ)-capSL2 g)*radius G:=
    (div_lt_iff₀ R).mp (by linarith)
  exact unique_SL2_root H L n N K B

theorem actual_long_root_selector(g G:ℝ)(H:|g|≤G)(n:ℕ)(N:0<n):
    ∃ p:ℕ→ℝ,∀ᶠ L in atTop,longRoot g G n L (p L):=by
  classical
  let p:ℕ→ℝ:=fun L=>if H:∃ x,longRoot g G n L x then Classical.choose H else 0
  refine ⟨p,?_⟩
  filter_upwards [eventually_long_root g G H n N] with L T
  have E:=T.exists
  dsimp [p]
  rw [dif_pos E]
  exact Classical.choose_spec E

theorem long_root_bound {g G:ℝ}(H:|g|≤G){n L:ℕ}{p:ℝ}(P:longRoot g G n L p)
    (K:capSL2 g<(L:ℝ)):
    p≤(2*π*(n:ℝ))/((L:ℝ)-capSL2 g):=by
  have X:=anglePairSL2_lip H (pairChart_closed_bound P.1)
    (show |(0:ℝ)|≤radius G by simpa using (radius_pos ((abs_nonneg _).trans H)).le)
  rw [SL2_zero,sub_zero,sub_zero,abs_of_pos P.2.1] at X
  have E:=P.2.2.1
  unfold countSL2 at E
  exact (le_div_iff₀ (sub_pos.mpr K)).mpr (by linarith [(abs_le.mp X).1])

theorem long_root_tends_zero {g G:ℝ}(H:|g|≤G){n:ℕ}{p:ℕ→ℝ}
    (P:∀ᶠ L in atTop,longRoot g G n L (p L)):
    Tendsto p atTop (𝓝[>] (0:ℝ)):=by
  have Ltop:Tendsto (fun L:ℕ=>(L:ℝ)-capSL2 g) atTop atTop:=by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (b+capSL2 g))] with L J
    linarith
  have F:Tendsto (fun L:ℕ=>2*π*(n:ℝ)/((L:ℝ)-capSL2 g)) atTop (𝓝 0):=by
    simpa only [div_eq_mul_inv,mul_zero,Function.comp_def] using tendsto_const_nhds.mul ((tendsto_inv_atTop_zero).comp Ltop)
  have K:∀ᶠ L:ℕ in atTop,capSL2 g<(L:ℝ):=tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop _)
  have A:∀ᶠ L:ℕ in atTop,0≤p L:=P.mono (fun _ X=>X.2.1.le)
  have B:∀ᶠ L:ℕ in atTop,p L≤2*π*(n:ℝ)/((L:ℝ)-capSL2 g):=by
    filter_upwards [P,K] with L J Q
    exact long_root_bound H J Q
  apply tendsto_nhdsWithin_iff.mpr
  exact ⟨squeeze_zero' A B F,P.mono (fun _ J=>J.2.1)⟩

theorem actual_long_root_first_limit {g G:ℝ}(H:|g|≤G){n:ℕ}{p:ℕ→ℝ}
    (P:∀ᶠ L in atTop,longRoot g G n L (p L)):
    Tendsto (fun L:ℕ=>(L:ℝ)*p L) atTop (𝓝 (2*π*(n:ℝ))):=by
  have T: Tendsto p atTop (𝓝 (0:ℝ)):=(long_root_tends_zero H P).mono_right nhdsWithin_le_nhds
  have B: Tendsto (fun L:ℕ=>anglePairSL2 g (p L)/p L) atTop (𝓝 1):=
    (actual_SL2_phase_ratio g).comp (long_root_tends_zero H P)
  have U:Tendsto (fun L:ℕ=>anglePairSL2 g (p L)) atTop (𝓝 0):=by
    have V:=T.mul B
    rw [zero_mul] at V
    apply V.congr'
    filter_upwards [P] with L Q
    field_simp [Q.2.1.ne']
  have F:Tendsto (fun L:ℕ=>2*π*(n:ℝ)-anglePairSL2 g (p L)) atTop (𝓝 (2*π*(n:ℝ))):=by
    simpa using tendsto_const_nhds.sub U
  apply F.congr'
  filter_upwards [P] with L Q
  have E:=Q.2.2.1
  unfold countSL2 at E
  linarith

theorem actual_long_root_second_limit {g G:ℝ}(H:|g|≤G){n:ℕ}{p:ℕ→ℝ}
    (P:∀ᶠ L in atTop,longRoot g G n L (p L)):
    Tendsto (fun L:ℕ=>(L:ℝ)*((L:ℝ)*p L-2*π*(n:ℝ))) atTop (𝓝 (-2*π*(n:ℝ))):=by
  have A:=actual_long_root_first_limit H P
  have B: Tendsto (fun L:ℕ=>anglePairSL2 g (p L)/p L) atTop (𝓝 1):=
    (actual_SL2_phase_ratio g).comp (long_root_tends_zero H P)
  have T:= (A.mul B).neg
  simp only [mul_one] at T
  rw [show -(2*π*(n:ℝ))= -2*π*(n:ℝ) by ring] at T
  apply T.congr'
  filter_upwards [P] with L Q
  have E:=Q.2.2.1
  unfold countSL2 at E
  rw [show (L:ℝ)*p L-2*π*(n:ℝ)= -anglePairSL2 g (p L) by linarith]
  field_simp [Q.2.1.ne']

#print axioms actual_long_root_selector
#print axioms actual_long_root_second_limit
end AdS5CFT4.Perturbative.BetheFiniteG
