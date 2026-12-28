import AdS5CFT4.Perturbative.BESBMNUniformChart
import AdS5CFT4.Perturbative.SL2FiniteGPhysicalRoot

/-! Uniform full physical angle on a fixed compact scaled momentum
interval. The actual charge sum—not its perturbative truncation—
is controlled for every positive g, and the genuine remaining
rational phases are bounded once K/g≤1. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BetheFiniteG
open Real Set Filter BES MagnonRep
open scoped Topology
set_option backward.isDefEq.respectTransparency false

theorem scaled_pair_cont{g K:ℝ}(G:0<g)(K0:0≤K):
    ContinuousOn (fun P=>theta g (P/g) (-(P/g))) (Icc 0 K):=by
  let R:=bmnRadius K
  have R0:=bmnRadius_nonneg K0
  have S:=bmnMajor_summable R0 (bmnRadius_lt_one K0) K K
  have C (k:ℕ×ℕ):Continuous (fun P=>bmnTerm g P (-P) k):=by
    have U:Continuous (fun P:ℝ=>allTerm g (P/g) (-(P/g)) k):=(pairTerm_cont g k).comp (by fun_prop)
    convert U.const_mul g using 1
    funext P
    change bmnTerm g P (-P) k=g*allTerm g (P/g) (-(P/g)) k
    unfold bmnTerm
    rw [neg_div]
  have A:ContinuousOn (fun P=>∑'k:ℕ×ℕ,bmnTerm g P (-P) k) (Icc 0 K):=by
    apply continuousOn_tsum (fun k=>(C k).continuousOn) S
    intro k P hp
    have T:|P|≤K:=by rw [abs_of_nonneg hp.1];exact hp.2
    apply (actual_bmn_term_bound g P (-P) R k G (uniform_bmn_amplitude G T) (uniform_bmn_amplitude G (by simpa using T))).trans
    unfold bmnMajor
    rw [abs_neg,abs_of_nonneg hp.1,abs_of_nonneg K0]
    have Z:=strongCapMass_nonneg
    have W1:0≤bmnWeight R k.1:=by unfold bmnWeight;positivity
    have W2:0≤bmnWeight R k.2:=by unfold bmnWeight;positivity
    gcongr
    all_goals first | exact hp.1 | exact hp.2
  have Z:ContinuousOn (fun P=>(∑'k:ℕ×ℕ,bmnTerm g P (-P) k)/g) (Icc 0 K):=A.div_const g
  convert Z using 1
  funext P
  simp only [bmnTerm,tsum_mul_left,neg_div,theta]
  field_simp [G.ne']

theorem bmn_bare_bound(g p:ℝ)(P:|p|≤1):|bareAngle g p|≤2* |p|:=by
  have C:=cos_small P
  have E:=energy_ge_one g p
  have D:1/2≤energy g p*cos (p/2):=by
    have T:=mul_le_mul_of_nonneg_right E (show 0≤cos (p/2) by linarith)
    linarith
  unfold bareAngle cotRecip
  rw [abs_mul,abs_of_pos (by norm_num:(0:ℝ)<2)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.abs_arctan_le_abs.trans
  rw [abs_div,abs_of_pos (by linarith:0<energy g p*cos (p/2))]
  apply (div_le_iff₀ (by linarith)).mpr
  have S:=abs_sin_le_abs (x:=p/2)
  rw [abs_div,abs_of_pos (by norm_num:(0:ℝ)<2)] at S
  exact S.trans (by nlinarith [mul_nonneg (abs_nonneg p) (show 0≤energy g p*cos (p/2)-1/2 by linarith)])

theorem bmn_extra_bound(g p:ℝ)(P:|p|≤1):|pairExtra g p|≤4* |p|:=by
  have C:0≤cos p:=Real.cos_nonneg_of_mem_Icc ⟨by linarith [(abs_le.mp P).1,Real.pi_gt_three],by linarith [(abs_le.mp P).2,Real.pi_gt_three]⟩
  have E:amplitude g p^2≤1:=by
    rw [←sq_abs (amplitude g p)]
    exact (pow_le_pow_left₀ (abs_nonneg _) (amplitude_abs_lt_one g p).le 2).trans_eq (by norm_num)
  have D:1≤1+amplitude g p^2*cos p:=by linarith [mul_nonneg (sq_nonneg (amplitude g p)) C]
  unfold pairExtra
  rw [abs_mul,abs_of_pos (by norm_num:(0:ℝ)<4)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.abs_arctan_le_abs.trans
  rw [abs_div,abs_mul,abs_of_nonneg (sq_nonneg _),abs_of_pos (by linarith:0<1+amplitude g p^2*cos p)]
  apply (div_le_iff₀ (by linarith)).mpr
  calc
    _≤1* |sin p|:=mul_le_mul_of_nonneg_right E (abs_nonneg _)
    _≤|p|:=by simpa using (abs_sin_le_abs (x:=p))
    _≤|p| * (1+amplitude g p^2*cos p):=by simpa using mul_le_mul_of_nonneg_left D (abs_nonneg p)

theorem actual_scaled_SL2_angle_bound{g K P:ℝ}(G:0<g)(KG:K≤g)(P0:|P|≤K):
    |anglePairSL2 g (P/g)|≤(6*K+2*bmnPhaseCap K)/g:=by
  have K0:0≤K:=(abs_nonneg _).trans P0
  have W:|P/g|≤1:=by rw [abs_div,abs_of_pos G,div_le_iff₀ G,one_mul];exact P0.trans KG
  have U:=uniform_bmn_phase G P0 (show |-P|≤K by simpa using P0)
  rw [neg_div,abs_mul,abs_of_pos G] at U
  have T:|theta g (P/g) (-(P/g))|≤bmnPhaseCap K/g:=(le_div_iff₀ G).mpr (by linarith)
  unfold anglePairSL2 scatteringAngle
  rw [show bareAngle g (P/g)+2*theta g (P/g) (-(P/g))-4*theta g (P/g) (-(P/g))=
    bareAngle g (P/g)-2*theta g (P/g) (-(P/g)) by ring]
  refine (abs_add_le _ _).trans ?_
  apply (add_le_add (abs_sub _ _) le_rfl).trans
  rw [abs_mul,abs_of_pos (by norm_num:(0:ℝ)<2)]
  have H:=add_le_add (add_le_add (bmn_bare_bound g (P/g) W) (mul_le_mul_of_nonneg_left T (by norm_num:0≤(2:ℝ)))) (bmn_extra_bound g (P/g) W)
  apply H.trans
  rw [abs_div,abs_of_pos G]
  apply (le_div_iff₀ G).mpr
  field_simp [G.ne']
  nlinarith only [P0]

#print axioms actual_scaled_SL2_angle_bound
end AdS5CFT4.Perturbative.BetheFiniteG
