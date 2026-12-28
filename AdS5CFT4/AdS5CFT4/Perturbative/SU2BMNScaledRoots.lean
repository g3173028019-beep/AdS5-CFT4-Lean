import AdS5CFT4.Perturbative.SL2BMNPhysicalQuantization
import AdS5CFT4.Perturbative.BESBMNMovingPhase

/-! Same-sector two-sphere-impurity SU(2) Bethe–Yang root at J large
and fixed λ′=16π²/ell². The physical trace length is L=J+2, not J
and not the earlier SL(2) sign. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BetheFiniteG
open Real BES MagnonRep Set Filter
open scoped Topology
set_option backward.isDefEq.respectTransparency false

def sphereBMNg(ell:ℝ)(J:ℕ):ℝ:=(J:ℝ)/ell

theorem sphereBMNg_top{ell:ℝ}(E:0<ell):Tendsto (sphereBMNg ell) atTop atTop:=by
  apply tendsto_atTop.mpr
  intro r
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (r*ell))] with J H
  exact (le_div_iff₀ E).mpr H

def sphereBMNRoot(ell:ℝ)(J n:ℕ)(K P:ℝ):Prop:=
  P∈Ioc 0 K ∧ count (sphereBMNg ell J) (J+2) (P/sphereBMNg ell J)=2*Real.pi*(n:ℝ) ∧
    root (sphereBMNg ell J) (J+2) (P/sphereBMNg ell J)

theorem scaled_SU2_angle_bound{g K P:ℝ}(G:0<g)(KG:K≤g)(P0:|P|≤K):
    |scatteringAngle g (P/g)|≤(2*K+2*bmnPhaseCap K)/g:=by
  have W:|P/g|≤1:=by rw [abs_div,abs_of_pos G,div_le_iff₀ G,one_mul];exact P0.trans KG
  have U:=uniform_bmn_phase G P0 (show |-P|≤K by simpa using P0)
  rw [neg_div,abs_mul,abs_of_pos G] at U
  have T:|theta g (P/g) (-(P/g))|≤bmnPhaseCap K/g:=(le_div_iff₀ G).mpr (by linarith)
  unfold scatteringAngle
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_pos (by norm_num:(0:ℝ)<2)]
  have H:=add_le_add (bmn_bare_bound g (P/g) W) (mul_le_mul_of_nonneg_left T (by norm_num:0≤(2:ℝ)))
  apply H.trans
  rw [abs_div,abs_of_pos G]
  apply (le_div_iff₀ G).mpr
  field_simp [G.ne']
  linarith only [P0]

theorem scaled_SU2_count_cont{g K:ℝ}(G:0<g)(K0:0≤K)(KG:K≤g)(L:ℕ):
    ContinuousOn (fun P=>count g L (P/g)) (Icc 0 K):=by
  have Q:Continuous (fun P:ℝ=>P/g):=by fun_prop
  have W:MapsTo (fun P:ℝ=>P/g) (Icc 0 K) (Icc (-1) 1):=by
    intro P hp
    refine ⟨by linarith [div_nonneg hp.1 G.le],?_⟩
    exact (div_le_iff₀ G).mpr (by linarith [hp.2])
  have B:ContinuousOn (fun P=>bareAngle g (P/g)) (Icc 0 K):=(bare_cont g).comp Q.continuousOn W
  have T:=scaled_pair_cont G K0
  have F:=((Q.continuousOn.const_mul (L:ℝ)).sub (B.add (T.const_mul 2)))
  convert F using 1
  funext P
  change count g L (P/g)=(L:ℝ)*(P/g)-(bareAngle g (P/g)+2*theta g (P/g) (-(P/g)))
  rfl

theorem actual_scaled_SU2_root{g K:ℝ}(G:0<g)(K0:0<K)(KG:K≤g)(L n:ℕ)(N:0<n)
    (S:2*Real.pi*(n:ℝ)+(2*K+2*bmnPhaseCap K)/g < (L:ℝ)*(K/g)):
    ∃ P:ℝ,P∈Ioc 0 K ∧ count g L (P/g)=2*Real.pi*(n:ℝ) ∧ root g L (P/g):=by
  have Z:count g L (0/g)=0:=by simp [count,zero_angle]
  have A:2*Real.pi*(n:ℝ)<count g L (K/g):=by
    have T:|K|≤K:=by rw [abs_of_pos K0]
    have B:=scaled_SU2_angle_bound G KG T
    unfold count
    linarith [(abs_le.mp B).2]
  obtain ⟨P,H,E⟩:=intermediate_value_Icc K0.le (scaled_SU2_count_cont G K0.le KG L)
    (show 2*Real.pi*(n:ℝ)∈Icc (count g L (0/g)) (count g L (K/g)) from
      ⟨by rw [Z];positivity,A.le⟩)
  change count g L (P/g)=2*Real.pi*(n:ℝ) at E
  have P0:0<P:=by
    by_contra! F
    rw [le_antisymm F H.1,Z] at E
    have J:0<2*Real.pi*(n:ℝ):=by positivity
    linarith
  exact ⟨P,⟨P0,H.2⟩,E,full_cyclic_root g L n (P/g) (div_pos P0 G)
    ((div_le_iff₀ G).mpr (by linarith [H.2])) E⟩

theorem actual_sphere_BMN_branch{ell:ℝ}(E:0<ell)(n:ℕ)(N:0<n):
    ∃ K:ℝ,∃ P:ℕ→ℝ,∀ᶠ J in atTop,sphereBMNRoot ell J n K (P J):=by
  let k:ℝ:=2*Real.pi*(n:ℝ)
  let K:=2*k/ell
  let g:=sphereBMNg ell
  have k0:0<k:=by dsimp [k];positivity
  have K0:0<K:=by dsimp [K];positivity
  have J:ell*K=2*k:=by dsimp [K];field_simp [E.ne']
  have M:k<ell*K:=by rw [J];linarith
  have G:=sphereBMNg_top E
  let C:=2*K+2*bmnPhaseCap K
  have T:Tendsto (fun J:ℕ=>k+C/g J) atTop (𝓝 k):=by
    simpa only [div_eq_mul_inv,mul_zero,add_zero,Function.comp_def] using (((tendsto_inv_atTop_zero).comp G).const_mul C).const_add k
  have L:∀ᶠ J:ℕ in atTop,k+C/g J<ell*K:=T (Iio_mem_nhds M)
  have U:∀ᶠ J in atTop, K≤g J:=G (eventually_ge_atTop K)
  have V:∀ᶠ J:ℕ in atTop,∃ P,sphereBMNRoot ell J n K P:=by
    filter_upwards [L,U] with J H A
    have Z:0<g J:=K0.trans_le A
    have F:(J:ℝ)*(K/g J)=ell*K:=by
      have N:(J:ℝ)≠0:=by
        intro X;have Y:g J=0:=by unfold g sphereBMNg;rw [X,zero_div]
        linarith
      unfold g sphereBMNg
      field_simp [E.ne',N]
    have B:ell*K≤((J+2:ℕ):ℝ)*(K/g J):=by
      rw [←F,Nat.cast_add,Nat.cast_ofNat]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    exact actual_scaled_SU2_root Z K0 A (J+2) n N (H.trans_le B)
  classical
  let P:ℕ→ℝ:=fun J=>if H:∃r,sphereBMNRoot ell J n K r then Classical.choose H else 0
  refine ⟨K,P,?_⟩
  filter_upwards [V] with J R
  dsimp [P];rw [dif_pos R]
  exact Classical.choose_spec R

#print axioms actual_sphere_BMN_branch
end AdS5CFT4.Perturbative.BetheFiniteG
