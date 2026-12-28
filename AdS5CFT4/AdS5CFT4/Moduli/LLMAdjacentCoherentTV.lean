import AdS5CFT4.Moduli.LLMAdjacentGammaTV
import AdS5CFT4.Moduli.LLMBargmannSea
import Mathlib.Analysis.SpecialFunctions.Stirling
noncomputable section
namespace AdS5CFT4.Moduli.LLM.Probe
open Real Set Filter MeasureTheory Finset
open scoped BigOperators Topology

def radialFill(S:Finset ℕ)(s:ℝ):ℝ:=LLM.coherentFill S ((sqrt s:ℝ):ℂ)
lemma actual_radial_fill(S:Finset ℕ){s:ℝ}(hs:0≤s):radialFill S s=∑k∈S,gammaWeight k s:=by
 unfold radialFill
 rw [LLM.coherent_trace,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _),sq_sqrt hs]
 apply sum_congr rfl;intro k _
 unfold LLM.weight gammaWeight
 ring
theorem actual_radial_mass(S:Finset ℕ):(∫s in Ioi (0:ℝ),radialFill S s)=(S.card:ℝ):=by
 have E:(∫s in Ioi (0:ℝ),radialFill S s)=∫s in Ioi (0:ℝ),∑k∈S,gammaWeight k s:=by
  apply setIntegral_congr_fun measurableSet_Ioi;intro s hs;exact actual_radial_fill S hs.le
 rw [E,integral_finsetSum S (fun k _=>gamma_weight_integrable k)]
 have G(j:ℕ):(∫s in Ioi (0:ℝ),gammaWeight j s)=1:=by simpa [gammaMoment] using gamma_mass j
 simp_rw [G]
 simp

def moveLevel(S:Finset ℕ)(k:ℕ):Finset ℕ:=insert (k+1) (S.erase k)
lemma moved_card(S:Finset ℕ){k:ℕ}(hk:k∈S)(hn:k+1∉S):(moveLevel S k).card=S.card:=by
 unfold moveLevel
 have H:k+1∉S.erase k:=fun h=>hn (mem_erase.mp h).2
 rw [card_insert_of_notMem H,card_erase_of_mem hk]
 have P:0<S.card:=card_pos.mpr ⟨k,hk⟩
 omega
lemma actual_adjacent_fill_difference(S:Finset ℕ){k:ℕ}(hk:k∈S)(hn:k+1∉S){s:ℝ}(hs:0≤s):
 radialFill (moveLevel S k) s-radialFill S s=gammaWeight (k+1) s-gammaWeight k s:=by
 rw [actual_radial_fill _ hs,actual_radial_fill _ hs,moveLevel,sum_insert (fun e=>hn (mem_erase.mp e).2)]
 have E:=sum_erase_add S (fun j=>gammaWeight j s) hk
 linarith
/-- Normalized TV of the one-body coherent radial marginal when ranks agree. -/
def radialTV(S T:Finset ℕ):ℝ:=(∫s in Ioi (0:ℝ),|radialFill T s-radialFill S s|)/(2*S.card)
theorem actual_adjacent_TV(S:Finset ℕ){k:ℕ}(hk:k∈S)(hn:k+1∉S):
 radialTV S (moveLevel S k)=gammaWeight (k+1) ((k:ℝ)+1)/S.card:=by
 have E:(∫s in Ioi (0:ℝ),|radialFill (moveLevel S k) s-radialFill S s|)=adjacentL1 k:=by
  unfold adjacentL1
  apply setIntegral_congr_fun measurableSet_Ioi;intro s hs
  dsimp only
  rw [actual_adjacent_fill_difference S hk hn hs.le,abs_sub_comm]
 rw [radialTV,E,actual_adjacent_L1]
 have P:0<S.card:=card_pos.mpr ⟨k,hk⟩
 field_simp [show (S.card:ℝ)≠0 by exact_mod_cast P.ne'] <;>ring

lemma peak_stirling {n:ℕ}(np:0<n):sqrt (n:ℝ)*gammaWeight n (n:ℝ)=1/(sqrt 2*Stirling.stirlingSeq n):=by
 have N:0<(n:ℝ):=by exact_mod_cast np
 have E:exp (-(n:ℝ))=((exp 1)^n)⁻¹:=by rw [exp_neg,←exp_natCast_mul,mul_one]
 rw [gammaWeight,Stirling.stirlingSeq,E,sqrt_mul (by norm_num:0≤(2:ℝ)),div_pow]
 field_simp [N.ne',(sqrt_pos.mpr N).ne',show (sqrt (2:ℝ))≠0 by positivity,
  (exp_pos 1).ne',show (n.factorial:ℝ)≠0 by positivity] <;>ring
theorem actual_adjacent_L1_scaling:Tendsto (fun k:ℕ=>sqrt ((k:ℝ)+1)*adjacentL1 k) atTop (𝓝 (2/(sqrt 2*sqrt π))):=by
 have S:=Stirling.tendsto_stirlingSeq_sqrt_pi.comp (tendsto_add_atTop_nat 1)
 have L:Tendsto (fun k:ℕ=>2/(sqrt 2*Stirling.stirlingSeq (k+1))) atTop (𝓝 (2/(sqrt 2*sqrt π))):=
  tendsto_const_nhds.div (S.const_mul _) (by positivity)
 apply L.congr
 intro k
 rw [actual_adjacent_L1]
 have E:=peak_stirling (n:=k+1) (Nat.succ_pos _)
 push_cast at E
 calc
  _=2*(1/(sqrt 2*Stirling.stirlingSeq (k+1))):=by ring
  _=2*(sqrt ((k:ℝ)+1)*gammaWeight (k+1) ((k:ℝ)+1)):=by rw [E]
  _=_:=by ring
#print axioms actual_radial_mass
#print axioms actual_adjacent_TV
#print axioms actual_adjacent_L1_scaling
end AdS5CFT4.Moduli.LLM.Probe
