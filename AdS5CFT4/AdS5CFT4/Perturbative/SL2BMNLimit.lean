import AdS5CFT4.Perturbative.SL2BMNCount

/-! Simultaneous strong-g and long-chain BMN scaling with a fixed
integer mode. This is an actual asymptotic Bethe–Yang state existence
and energy limit, not an assertion about exponentially small wrapping. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BetheFiniteG
open Real Set Filter BES MagnonRep
open scoped Topology
set_option backward.isDefEq.respectTransparency false

theorem actual_bmn_branch{g:ℕ→ℝ}{ell:ℝ}(G:Tendsto g atTop atTop)
    (Q:Tendsto (fun L:ℕ=>(L:ℝ)/g L) atTop (𝓝 ell))(E:0<ell)(n:ℕ)(N:0<n):
    ∃ K:ℝ,∃ P:ℕ→ℝ,∀ᶠ L in atTop, bmnRoot (g L) L n K (P L):=by
  let k:ℝ:=2*Real.pi*(n:ℝ)
  let K:=2*k/ell
  have k0:0<k:=by dsimp [k];positivity
  have K0:0<K:=by dsimp [K];positivity
  have J:ell*K=2*k:=by dsimp [K];field_simp [E.ne']
  have M:k<ell*K:=by rw [J];linarith
  let cap:=6*K+2*bmnPhaseCap K
  have H1:Tendsto (fun L:ℕ=>k+cap/g L) atTop (𝓝 k):=by
    simpa only [div_eq_mul_inv,mul_zero,add_zero,Function.comp_def] using (((tendsto_inv_atTop_zero).comp G).const_mul cap).const_add k
  have H2:Tendsto (fun L:ℕ=>(L:ℝ)*(K/g L)) atTop (𝓝 (ell*K)):=by
    convert Q.mul_const K using 1
    funext L;ring
  have M1:k<(k+ell*K)/2:=by linarith only [M]
  have M2:(k+ell*K)/2<ell*K:=by linarith only [M]
  have B:∀ᶠ L:ℕ in atTop, k+cap/g L<(k+ell*K)/2:=H1 (Iio_mem_nhds M1)
  have C:∀ᶠ L:ℕ in atTop, (k+ell*K)/2<(L:ℝ)*(K/g L):=H2 (Ioi_mem_nhds M2)
  have D:∀ᶠ L in atTop, K≤g L:=G (eventually_ge_atTop K)
  have T:∀ᶠ L in atTop,∃ P,bmnRoot (g L) L n K P:=by
    filter_upwards [B,C,D] with L X Y J
    exact actual_bmn_root_exists (K0.trans_le J) K0 J L n N (X.trans Y)
  classical
  let P:ℕ→ℝ:=fun L:ℕ=>if H:∃ r,bmnRoot (g L) L n K r then Classical.choose H else 0
  refine ⟨K,P,?_⟩
  filter_upwards [T] with L R
  dsimp [P];rw [dif_pos R]
  exact Classical.choose_spec R

theorem actual_bmn_scaled_root_limit{g P:ℕ→ℝ}{ell K:ℝ}{n:ℕ}(G:Tendsto g atTop atTop)
    (Q:Tendsto (fun L:ℕ=>(L:ℝ)/g L) atTop (𝓝 ell))(E:0<ell)
    (B:∀ᶠ L in atTop,bmnRoot (g L) L n K (P L)):
    Tendsto P atTop (𝓝 (2*Real.pi*(n:ℝ)/ell)):=by
  let cap:=6*K+2*bmnPhaseCap K
  have U:∀ᶠ L in atTop,0<g L∧K≤g L:=G (show ∀ᶠ x:ℝ in atTop,0<x∧K≤x from
    (eventually_gt_atTop 0).and (eventually_ge_atTop K))
  have Z:Tendsto (fun L:ℕ=>anglePairSL2 (g L) (P L/g L)) atTop (𝓝 0):=by
    apply squeeze_zero_norm' _ (show Tendsto (fun L:ℕ=>cap/g L) atTop (𝓝 0) by
      simpa only [div_eq_mul_inv,mul_zero,Function.comp_def] using ((tendsto_inv_atTop_zero).comp G).const_mul cap)
    filter_upwards [U,B] with L J H
    rw [Real.norm_eq_abs]
    exact actual_scaled_SL2_angle_bound J.1 J.2 (by rw [abs_of_pos H.1.1];exact H.1.2)
  have T:= (tendsto_const_nhds.sub Z: Tendsto (fun L:ℕ=>2*Real.pi*(n:ℝ)-anglePairSL2 (g L) (P L/g L)) atTop (𝓝 (2*Real.pi*(n:ℝ)-0))).div Q E.ne'
  rw [sub_zero] at T
  apply T.congr'
  filter_upwards [U,B,eventually_gt_atTop (0:ℕ)] with L J H L0
  have D:=H.2.1
  unfold countSL2 at D
  have F:2*Real.pi*(n:ℝ)-anglePairSL2 (g L) (P L/g L)=(L:ℝ)*(P L/g L):=by linarith
  change (2*Real.pi*(n:ℝ)-anglePairSL2 (g L) (P L/g L))/((L:ℝ)/g L)=P L
  rw [F]
  have N:(L:ℝ)≠0:=by exact_mod_cast L0.ne'
  field_simp [J.1.ne',N]

theorem actual_bmn_pair_energy_limit{g P:ℕ→ℝ}{ell K:ℝ}{n:ℕ}(G:Tendsto g atTop atTop)
    (Q:Tendsto (fun L:ℕ=>(L:ℝ)/g L) atTop (𝓝 ell))(E:0<ell)
    (B:∀ᶠ L in atTop,bmnRoot (g L) L n K (P L)):
    Tendsto (fun L:ℕ=>2*(energy (g L) (P L/g L)-1)) atTop
      (𝓝 (2*(√(1+16*Real.pi^2*(n:ℝ)^2/ell^2)-1))):=by
  let k:=2*Real.pi*(n:ℝ)/ell
  have R:=actual_bmn_scaled_root_limit G Q E B
  change Tendsto P atTop (𝓝 k) at R
  have P0:Tendsto (fun L:ℕ=>P L/2) atTop (𝓝 (k/2)):=R.div_const 2
  have M:Tendsto (fun L:ℕ=>P L/2/g L) atTop (𝓝[≠] (0:ℝ)):=by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa only [div_eq_mul_inv,mul_zero,Function.comp_def] using P0.mul ((tendsto_inv_atTop_zero).comp G)
    · filter_upwards [B,G (eventually_gt_atTop (0:ℝ))] with L H J
      change 0<g L at J
      exact div_ne_zero (div_ne_zero H.1.1.ne' (by norm_num)) J.ne'
  have S:=tendsto_sin_div_nhdsNE_zero.comp M
  have T:Tendsto (fun L:ℕ=>g L*sin (P L/g L/2)) atTop (𝓝 (k/2)):=by
    have F:=P0.mul S
    rw [mul_one] at F
    apply F.congr'
    filter_upwards [B,G (eventually_gt_atTop (0:ℝ))] with L H J
    change 0<g L at J
    change (P L/2)*(sin (P L/2/g L)/(P L/2/g L))=g L*sin (P L/g L/2)
    rw [show P L/2/g L=P L/g L/2 by ring]
    field_simp [J.ne',H.1.1.ne']
  have F:=(((T.pow 2).const_mul 16).const_add 1)
  have D:=continuous_sqrt.continuousAt.tendsto.comp F
  have U:= (D.sub_const 1).const_mul 2
  convert U using 1
  · funext L
    unfold energy
    change _=2*(√(1+16*(g L*sin (P L/g L/2))^2)-1)
    rw [show 1+16*g L^2*sin (P L/g L/2)^2=1+16*(g L*sin (P L/g L/2))^2 by ring]
  · congr 1
    change 2*(√(1+16*Real.pi^2*(n:ℝ)^2/ell^2)-1)=2*(√(1+16*(k/2)^2)-1)
    rw [show 1+16*(k/2)^2=1+16*Real.pi^2*(n:ℝ)^2/ell^2 by dsimp [k];ring]

#print axioms actual_bmn_branch
#print axioms actual_bmn_pair_energy_limit
end AdS5CFT4.Perturbative.BetheFiniteG
