import AdS5CFT4.Perturbative.SL2BMNPhysicalQuantization

/-! Actual finite-g Bethe–Yang count and a root on every sufficiently
large compact BMN chart. No uniform small-|a| assumption or derivative
monotonicity is imposed. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BetheFiniteG
open Real Set Filter BES MagnonRep
open scoped Topology
set_option backward.isDefEq.respectTransparency false

theorem pairExtra_cont(g:ℝ):Continuous (pairExtra g):=by
  have A:=amp_cont g
  have N:Continuous (fun p=>amplitude g p^2*sin p):=A.pow 2 |>.mul continuous_sin
  have D:Continuous (fun p=>1+amplitude g p^2*cos p):=continuous_const.add ((A.pow 2).mul continuous_cos)
  have T (p:ℝ):0<1+amplitude g p^2*cos p:=by
    have B:amplitude g p^2<1:=by
      rw [←sq_abs (amplitude g p)]
      simpa using (sq_lt_sq₀ (abs_nonneg (amplitude g p)) (show 0≤(1:ℝ) by norm_num)).mpr (amplitude_abs_lt_one g p)
    have C:=mul_le_mul_of_nonneg_left (neg_one_le_cos p) (sq_nonneg (amplitude g p))
    linarith
  unfold pairExtra
  exact (continuous_arctan.comp (N.div D (fun p=>(T p).ne'))).const_mul 4

theorem actual_scaled_count_cont{g K:ℝ}(G:0<g)(K0:0≤K)(KG:K≤g)(L:ℕ):
    ContinuousOn (fun P=>countSL2 g L (P/g)) (Icc 0 K):=by
  have Q:Continuous (fun P:ℝ=>P/g):=by fun_prop
  have W:MapsTo (fun P:ℝ=>P/g) (Icc 0 K) (Icc (-1) 1):=by
    intro P hp
    refine ⟨by linarith [div_nonneg hp.1 G.le],?_⟩
    exact (div_le_iff₀ G).mpr (by linarith [hp.2])
  have B:ContinuousOn (fun P=>bareAngle g (P/g)) (Icc 0 K):=(bare_cont g).comp Q.continuousOn W
  have C:ContinuousOn (fun P=>pairExtra g (P/g)) (Icc 0 K):=((pairExtra_cont g).comp Q).continuousOn
  have T:=scaled_pair_cont G K0
  have F:=((Q.continuousOn.const_mul (L:ℝ)).add ((B.sub (T.const_mul 2)).add C))
  convert F using 1
  funext P
  change countSL2 g L (P/g)=(L:ℝ)*(P/g)+(bareAngle g (P/g)-2*theta g (P/g) (-(P/g))+pairExtra g (P/g))
  unfold countSL2 anglePairSL2 scatteringAngle
  ring

def bmnRoot(g:ℝ)(L n:ℕ)(K P:ℝ):Prop:=
  P∈Ioc 0 K ∧ countSL2 g L (P/g)=2*Real.pi*(n:ℝ) ∧ rootSL2 g L (P/g)

theorem actual_bmn_root_exists{g K:ℝ}(G:0<g)(K0:0<K)(KG:K≤g)(L n:ℕ)(N:0<n)
    (S:2*Real.pi*(n:ℝ)+(6*K+2*bmnPhaseCap K)/g < (L:ℝ)*(K/g)):
    ∃ P:ℝ,bmnRoot g L n K P:=by
  have Z:countSL2 g L (0/g)=0:=by simp [countSL2,SL2_zero]
  have A:2*Real.pi*(n:ℝ)<countSL2 g L (K/g):=by
    have T:|K|≤K:=by rw [abs_of_pos K0]
    have B:=actual_scaled_SL2_angle_bound G KG T
    unfold countSL2
    linarith [(abs_le.mp B).1]
  obtain ⟨P,H,E⟩:=intermediate_value_Icc K0.le (actual_scaled_count_cont G K0.le KG L)
    (show 2*Real.pi*(n:ℝ)∈Icc (countSL2 g L (0/g)) (countSL2 g L (K/g)) from
      ⟨by rw [Z];positivity,A.le⟩)
  change countSL2 g L (P/g)=2*Real.pi*(n:ℝ) at E
  have P0:0<P:=by
    by_contra! F
    rw [le_antisymm F H.1,Z] at E
    have J:0<2*Real.pi*(n:ℝ):=by positivity
    linarith
  exact ⟨P,⟨P0,H.2⟩,E,SL2_cyclic_global (div_pos P0 G)
    ((div_le_iff₀ G).mpr (by linarith [H.2])) L n E⟩

#print axioms actual_bmn_root_exists
end AdS5CFT4.Perturbative.BetheFiniteG
