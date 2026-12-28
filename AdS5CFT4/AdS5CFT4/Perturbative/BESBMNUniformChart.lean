import AdS5CFT4.Perturbative.BESBMNStrongFullPhase

/-! Uniform compact *physical* scaled momentum chart. Unlike the small
momentum chart at fixed g, it includes every bounded P=gp as g grows. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BES
open Real MagnonRep
set_option backward.isDefEq.respectTransparency false

def bmnRadius(K:ℝ):ℝ:=2*K/(1+2*K)

theorem bmnRadius_nonneg{K:ℝ}(K0:0≤K):0≤bmnRadius K:=by unfold bmnRadius;positivity

theorem bmnRadius_lt_one{K:ℝ}(K0:0≤K):bmnRadius K<1:=by
  unfold bmnRadius
  rw [div_lt_iff₀ (by positivity)]
  linarith

theorem uniform_bmn_amplitude{g P K:ℝ}(G:0<g)(P0:|P|≤K):
    |amplitude g (P/g)|≤bmnRadius K:=by
  let t:=4*g*sin (P/g/2)
  have K0:0≤K:=(abs_nonneg _).trans P0
  have T:|t|≤2*K:=by
    have B:=gsin_bmn_bound (P/2) G
    rw [abs_div,abs_of_pos (by norm_num:(0:ℝ)<2)] at B
    dsimp [t]
    rw [show P/g/2=(P/2)/g by ring,show 4*g*sin ((P/2)/g)=4*(g*sin ((P/2)/g)) by ring,
      abs_mul,abs_of_pos (by norm_num:(0:ℝ)<4)]
    linarith
  have E:energy g (P/g)^2=1+t^2:=by
    unfold energy t;rw [Real.sq_sqrt (by positivity)];ring
  have D:=energy_pos g (P/g)
  have U:|t|≤energy g (P/g):=by
    rw [←sq_le_sq₀ (abs_nonneg _) D.le,sq_abs,E]
    linarith
  have A:amplitude g (P/g)=t/(1+energy g (P/g)):=by unfold amplitude ρ t;ring
  rw [A,abs_div,abs_of_pos (by linarith:0<1+energy g (P/g))]
  calc
    _≤|t|/(1+|t|):=div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (by linarith)
    _≤bmnRadius K:=by
      unfold bmnRadius
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [T]

def bmnPhaseCap(K:ℝ):ℝ:=∑' k:ℕ×ℕ,bmnMajor (bmnRadius K) K K k

theorem bmnPhaseCap_nonneg{K:ℝ}(K0:0≤K):0≤bmnPhaseCap K:=by
  have R:=bmnRadius_nonneg K0
  have C:=strongCapMass_nonneg
  unfold bmnPhaseCap
  apply tsum_nonneg
  intro k
  unfold bmnMajor bmnWeight
  positivity

theorem uniform_bmn_phase{g P Q K:ℝ}(G:0<g)(P0:|P|≤K)(Q0:|Q|≤K):
    |g*theta g (P/g) (Q/g)|≤bmnPhaseCap K:=by
  have K0:0≤K:=(abs_nonneg _).trans P0
  let R:=bmnRadius K
  have R0:0≤R:=bmnRadius_nonneg K0
  have M0:=strongCapMass_nonneg
  have S:=bmnMajor_summable R0 (bmnRadius_lt_one K0) K K
  have D (k:ℕ×ℕ):‖bmnTerm g P Q k‖≤bmnMajor R K K k:=by
    apply (actual_bmn_term_bound g P Q R k G (uniform_bmn_amplitude G P0) (uniform_bmn_amplitude G Q0)).trans
    have PQ:=mul_le_mul P0 Q0 (abs_nonneg _) K0
    have W:0≤4*strongCapMass*bmnWeight R k.1*bmnWeight R k.2:=by unfold bmnWeight;positivity
    unfold bmnMajor
    rw [abs_of_nonneg K0]
    calc
      _= (4*strongCapMass*bmnWeight R k.1*bmnWeight R k.2)*(|P| * |Q|):=by ring
      _≤ (4*strongCapMass*bmnWeight R k.1*bmnWeight R k.2)*(K*K):=mul_le_mul_of_nonneg_left PQ W
      _=_:=by ring
  have U:Summable (fun k=>‖bmnTerm g P Q k‖):=S.of_norm_bounded (by intro k;simpa only [norm_norm] using D k)
  have V:= (norm_tsum_le_tsum_norm U).trans (U.tsum_le_tsum D S)
  simpa only [bmnTerm,Real.norm_eq_abs,tsum_mul_left,theta,bmnPhaseCap] using V

#print axioms uniform_bmn_amplitude
#print axioms uniform_bmn_phase
end AdS5CFT4.Perturbative.BES
