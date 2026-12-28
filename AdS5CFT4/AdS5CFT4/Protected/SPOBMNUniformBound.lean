import AdS5CFT4.Protected.SPOBMNLogBound
/-! The error bound is multiplicative for the actual Gaussian
normalization. It applies uniformly to every charge with 2J≤N,
with error going to zero as J³/N²→0, in particular J~sqrt N. -/
noncomputable section
namespace AdS5CFT4.Protected.SPOExact.BMN
open Finset Real
open scoped Classical

lemma one_packet_exp{N J r:ℕ}(hN:0<N)(hJ:0<J)(hs:2*J≤N)(hr:r<J):
 exp (-error N J)*exp (meanExponent N J r)≤(packet N J r)⁻¹ ∧
 (packet N J r)⁻¹≤exp (error N J)*exp (meanExponent N J r):=by
 have P:=packet_pos (show J≤N by omega) hJ r
 have E:=abs_le.mp (uniform_packet_log hN hJ hs hr)
 rw [←exp_add,←exp_add,←exp_log P,←exp_neg]
 constructor
 · apply exp_le_exp.mpr
   linarith
 · apply exp_le_exp.mpr
   linarith

lemma expMean_pos{N J:ℕ}(hJ:0<J):0 < expMean N J:=by
 unfold expMean
 apply div_pos _ (by exact_mod_cast hJ)
 exact Finset.sum_pos (fun i _=>exp_pos _) ⟨0,mem_range.mpr hJ⟩

theorem mean_exp_bound{N J:ℕ}(hN:0<N)(hJ:0<J)(hs:2*J≤N):
 exp (-error N J)*expMean N J≤ inverseMean N J ∧
 inverseMean N J≤exp (error N J)*expMean N J:=by
 have P:0<(J:ℝ):=by exact_mod_cast hJ
 unfold expMean inverseMean
 simp only [mul_div_assoc',Finset.mul_sum]
 constructor
 · apply (div_le_div_iff_of_pos_right P).mpr
   exact Finset.sum_le_sum (fun r hr=>(one_packet_exp hN hJ hs (mem_range.mp hr)).1)
 · apply (div_le_div_iff_of_pos_right P).mpr
   exact Finset.sum_le_sum (fun r hr=>(one_packet_exp hN hJ hs (mem_range.mp hr)).2)

theorem actual_uniform_BMN_bound{N J:ℕ}(hN:0<N)(hJ:0<J)(hs:2*J≤N):
 exp (-error N J)*(expMean N J)⁻¹≤relativeNorm N J ∧
 relativeNorm N J≤ exp (error N J)*(expMean N J)⁻¹:=by
 have h:=mean_exp_bound hN hJ hs
 have P:=inverseMean_pos (show J≤N by omega) hJ
 have Q:=expMean_pos (N:=N) hJ
 have L:=inv_anti₀ P h.2
 have U:=inv_anti₀ (mul_pos (exp_pos _) Q) h.1
 rw [actual_relativeNorm (show J≤N by omega) hJ]
 simpa [mul_inv_rev,exp_neg,mul_comm] using And.intro L U

#print axioms actual_uniform_BMN_bound
end AdS5CFT4.Protected.SPOExact.BMN
