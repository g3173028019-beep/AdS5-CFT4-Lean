import AdS5CFT4.Localization.WilsonOpenBESPhase
/-! Complete physical BES is o(p³) on opposite soft momenta at
any fixed finite g. Use the actual additional sine factor in all
Zhukovsky charges; the old O(p²) estimate cannot decide this. -/
noncomputable section
open Real Complex Set Filter
open scoped Topology
namespace AdS5CFT4.Localization.WilsonOpen
open Perturbative.BES Perturbative.MagnonRep
local notation "posZero" => 𝓝[>] (0:ℝ)

lemma softCharge_bound{g G p:ℝ}(H:|g|≤G)(P:|p|≤Perturbative.BetheFiniteG.radius G)(n:ℕ):
    |chargeReal g p n|≤|g| *|p|^2*(1/2:ℝ)^n:=by
  have A:=amp_small_chart H P
  have B:=actual_amplitude_small g p
  have C:|amplitude g p|^n≤(1/2:ℝ)^n:=pow_le_pow_left₀ (abs_nonneg _) A _
  have D:|Real.sin (((n:ℝ)+1)*(p/2))|≤((n:ℝ)+1)*|p|/2:=by
    refine Real.abs_sin_le_abs.trans_eq ?_
    rw [abs_mul,abs_of_pos (by positivity :0<(n:ℝ)+1),abs_div,abs_of_pos (by norm_num:0<(2:ℝ))]
    ring
  unfold chargeReal
  rw [abs_div,abs_mul,abs_mul,abs_of_pos (by norm_num:0<(2:ℝ)),abs_pow,abs_of_pos (by positivity:0<(n:ℝ)+1),pow_succ]
  have E:=mul_le_mul C B (abs_nonneg _) (by positivity:(0:ℝ)≤(1/2)^n)
  have K:=mul_le_mul (mul_le_mul_of_nonneg_left E (show 0≤(2:ℝ) by norm_num)) D (abs_nonneg _) (by positivity)
  exact (div_le_div_of_nonneg_right K (by positivity:0≤(n:ℝ)+1)).trans_eq (by field_simp <;>ring)

def softBESMajor(g:ℝ)(k:ℕ×ℕ):ℝ:=16*g^4*zeta 2*pairWeight k.1*pairWeight k.2
def softBESCap(g:ℝ):ℝ:=∑'k,softBESMajor g k

lemma softBESMajor_nonneg(g:ℝ)(k:ℕ×ℕ):0≤softBESMajor g k:=by unfold softBESMajor pairWeight;positivity [(zetaPos (s:=2) (by decide)).le]
lemma softBESCap_nonneg(g:ℝ):0≤softBESCap g:=tsum_nonneg (softBESMajor_nonneg g)
lemma softBESMajor_summable(g:ℝ):Summable (softBESMajor g):=by
  have A:=summable_pow_mul_geometric_of_norm_lt_one (R:=ℝ) 1 (r:=1/2) (by norm_num)
  have B:=summable_geometric_of_lt_one (by norm_num:0≤(1/2:ℝ)) (by norm_num:(1/2:ℝ)<1)
  have S:Summable pairWeight:=by unfold pairWeight;simpa only [pow_one,add_mul,one_mul] using A.add B
  have T:=S.mul_of_nonneg S (fun n=>by unfold pairWeight;positivity) (fun n=>by unfold pairWeight;positivity)
  convert T.mul_left (16*g^4*zeta 2) using 1
  ext k;unfold softBESMajor;ring

lemma softTerm_bound{g G p:ℝ}(H:|g|≤G)(P:|p|≤Perturbative.BetheFiniteG.radius G)(k:ℕ×ℕ):
    |allTerm g p (-p) k|≤softBESMajor g k*|p|^4:=by
  have P':|-p|≤Perturbative.BetheFiniteG.radius G:=by rwa [abs_neg]
  rcases k with ⟨n,m⟩
  have A:=softCharge_bound H P n
  have B:=softCharge_bound H P' m
  have C:=softCharge_bound H P' n
  have D:=softCharge_bound H P m
  rw [abs_neg] at B C
  have W:|chargeWedge g p (-p) n m|≤
      2*g^2*|p|^4*(1/2:ℝ)^n*(1/2:ℝ)^m:=by
    unfold chargeWedge
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_mul]
    exact (add_le_add (mul_le_mul A B (abs_nonneg _) (by positivity))
      (mul_le_mul C D (abs_nonneg _) (by positivity))).trans_eq (by ring_nf;rw [sq_abs];ring)
  unfold allTerm
  split
  · rw [abs_mul]
    exact (mul_le_mul (allCoefficient_bound g n m) W (abs_nonneg _) (by positivity [(zetaPos (s:=2) (by decide)).le])).trans_eq (by unfold softBESMajor pairWeight;ring)
  · rw [abs_zero]
    exact mul_nonneg (softBESMajor_nonneg _ _) (by positivity)

theorem actual_softBES_bound{g G p:ℝ}(H:|g|≤G)(P:|p|≤Perturbative.BetheFiniteG.radius G):
    |theta g p (-p)|≤softBESCap g*|p|^4:=by
  unfold theta softBESCap
  rw [←Real.norm_eq_abs,←tsum_mul_right]
  have J(k:ℕ×ℕ):‖allTerm g p (-p) k‖≤softBESMajor g k*|p|^4:=by rw [Real.norm_eq_abs];exact softTerm_bound H P k
  have S:Summable (fun k=>‖allTerm g p (-p) k‖):=Summable.of_nonneg_of_le (fun _=>norm_nonneg _) J ((softBESMajor_summable g).mul_right _)
  exact (norm_tsum_le_tsum_norm S).trans (S.tsum_le_tsum J ((softBESMajor_summable g).mul_right _))

theorem actual_bulk_soft(g:ℝ):
    Tendsto (fun p=>theta g p (-p)/p^3) posZero (𝓝 0):=by
  let G:=|g|+1
  have H:|g|≤G:=by unfold G;linarith
  have R:=Perturbative.BetheFiniteG.radius_pos ((abs_nonneg _).trans H)
  have D:Tendsto (fun p:ℝ=>softBESCap g*p) posZero (𝓝 0):=by
    have C:Tendsto (fun p:ℝ=>p) posZero (𝓝 0):=nhdsWithin_le_nhds
    simpa only [mul_zero] using C.const_mul (softBESCap g)
  apply squeeze_zero_norm' _ D
  filter_upwards [(gt_mem_nhds R).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with p P S
  have P0:0<p:=S
  have J:=actual_softBES_bound H (show |p|≤Perturbative.BetheFiniteG.radius G by rw [abs_of_pos P0];exact P.le)
  rw [Real.norm_eq_abs,abs_div,abs_of_pos (pow_pos P0 _)] at ⊢
  apply (div_le_iff₀ (pow_pos P0 _)).mpr
  exact (show |theta g p (-p)|≤softBESCap g*p^4 by simpa only [abs_of_pos P0] using J).trans_eq (by ring)

#print axioms actual_softBES_bound
#print axioms actual_bulk_soft
end AdS5CFT4.Localization.WilsonOpen
