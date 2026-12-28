import AdS5CFT4.Protected.PlanarGenusReal

/-! Exact first genus correction of the true finite-rank monic SPO
 norm, as a finite sum of actual sewing counts over true cycle
 classes. The diagonal two-loop-defect coefficient is reduced by
 the square of every first-defect off-diagonal coupling divided by
 its positive planar Gram norm. This is an independent original
 Gram inverse readout, not the bare raw-trace genus coefficient. -/
noncomputable section
namespace AdS5CFT4.Protected.SingleParticle.PlanarMonic
open Matrix Finset Filter
open AdS5CFT4.Protected.OneBridge (monicNorm monicNorm_positive)
open scoped Classical Topology
local instance genusFinalFinite(p:ℕ):Fintype (Shape p):=Fintype.ofFinite _
local instance genusFinalEq(p:ℕ):DecidableEq (Shape p):=Classical.decEq _

def otherShapes(p:ℕ):Finset (Shape p):=univ.erase (singleShape p)

def genusMonic(p:ℕ):ℝ:=realCoeff (k:=2) (singleShape p) (singleShape p)-
 ∑i∈otherShapes p,(realCoeff (k:=1) (singleShape p) i)^2/(realLead i)

lemma exact_real_single_row(p N:ℕ)(hN:0<N)(h:(gramScale p N).det≠0):
 (∑j:Shape p,(gramScale p N (singleShape p) j).re*(dualCoeff p N j).re)=1:=by
 have E:=exact_inverse_column p N h (singleShape p)
 rw [if_pos rfl] at E
 have H:=congrArg Complex.re E
 rw [Complex.re_sum] at H
 simp_rw [Complex.mul_re,gramScale_im_zero p N hN,zero_mul,sub_zero,Complex.one_re] at H
 exact H

lemma exact_monic_gram_read{p N:ℕ}(hp:2≤p)(hN:p≤N)(h:(gramScale p N).det≠0):
 monicNorm N p/(N:ℝ)^p=(gramScale p N (singleShape p) (singleShape p)).re+
 (∑j∈otherShapes p,(gramScale p N (singleShape p) j).re*(dualCoeff p N j).re)/(dualCoeff p N (singleShape p)).re:=by
 let t:=singleShape p
 let v:ℝ:=(dualCoeff p N t).re
 have E:=exact_real_single_row p N (by omega) h
 change (∑j:Shape p,(gramScale p N t j).re*(dualCoeff p N j).re)=1 at E
 rw [←sum_erase_add univ _ (mem_univ t)] at E
 change (∑j∈otherShapes p,(gramScale p N t j).re*(dualCoeff p N j).re)+(gramScale p N t t).re*v=1 at E
 have H:=normalized_monic_inverse hp hN h
 change monicNorm N p/(N:ℝ)^p=v⁻¹ at H
 have G:0<monicNorm N p/(N:ℝ)^p:=div_pos (monicNorm_positive (by omega) hN) (pow_pos (by exact_mod_cast (show 0<N by omega)) _)
 have hv:v≠0:=by intro K;rw [H,K,_root_.inv_zero] at G;exact (lt_irrefl 0) G
 change monicNorm N p/(N:ℝ)^p=(gramScale p N t t).re+
  (∑j∈otherShapes p,(gramScale p N t j).re*(dualCoeff p N j).re)/v
 rw [H]
 field_simp [hv]
 linarith

theorem exact_scaled_monic_genus{p N:ℕ}(hp:2≤p)(hN:p≤N)(h:(gramScale p N).det≠0):
 (N:ℝ)^2*(monicNorm N p/(N:ℝ)^p-(p:ℝ))=
 (N:ℝ)^2*((gramScale p N (singleShape p) (singleShape p)).re-(p:ℝ))+
  (∑j∈otherShapes p,((N:ℝ)*(gramScale p N (singleShape p) j).re)*((N:ℝ)*(dualCoeff p N j).re))/(dualCoeff p N (singleShape p)).re:=by
 rw [exact_monic_gram_read hp hN h]
 have E:(∑j∈otherShapes p,((N:ℝ)*(gramScale p N (singleShape p) j).re)*((N:ℝ)*(dualCoeff p N j).re))=
  (N:ℝ)^2*(∑j∈otherShapes p,(gramScale p N (singleShape p) j).re*(dualCoeff p N j).re):=by
  rw [mul_sum];apply sum_congr rfl;intro j hj;ring
 rw [E]
 ring

theorem actual_monic_genus_limit(p:ℕ)(hp:2≤p):
 Tendsto (fun N:ℕ=>(N:ℝ)^2*(monicNorm N p/(N:ℝ)^p-(p:ℝ))) atTop (𝓝 (genusMonic p)):=by
 let t:=singleShape p
 have D:=gram_second_real_single p hp
 have E:=tendsto_finsetSum (otherShapes p) (fun j hj=>
  (gram_first_real_off p (Ne.symm (mem_erase.mp hj).1)).mul (actual_real_dual_first p hp j (mem_erase.mp hj).1))
 have J:=actual_real_dual_single p hp
 have hP:(p:ℝ)≠0:=by exact_mod_cast (show p≠0 by omega)
 have K:=E.div J (inv_ne_zero hP)
 have L:(∑j∈otherShapes p,realCoeff (k:=1) t j*(-realCoeff (k:=1) j t/((p:ℝ)*realLead j)))/(p:ℝ)⁻¹=
   -(∑j∈otherShapes p,(realCoeff (k:=1) t j)^2/(realLead j)):=by
  rw [div_inv_eq_mul,sum_mul,←sum_neg_distrib]
  apply sum_congr rfl;intro j hj
  rw [realCoeff_first_symm p j t]
  field_simp [hP,(realLead_pos j).ne'] <;>ring
 change Tendsto (fun N:ℕ=>(∑j∈otherShapes p,((N:ℝ)*(gramScale p N t j).re)*((N:ℝ)*(dualCoeff p N j).re))/(dualCoeff p N t).re) atTop
  (𝓝 ((∑j∈otherShapes p,realCoeff (k:=1) t j*(-realCoeff (k:=1) j t/((p:ℝ)*realLead j)))/(p:ℝ)⁻¹)) at K
 rw [L] at K
 have U:=D.add K
 change Tendsto (fun N:ℕ=>(N:ℝ)^2*((gramScale p N t t).re-(p:ℝ))+
  (∑j∈otherShapes p,((N:ℝ)*(gramScale p N t j).re)*((N:ℝ)*(dualCoeff p N j).re))/(dualCoeff p N t).re) atTop (𝓝 (genusMonic p)) at U
 apply U.congr'
 filter_upwards [eventual_gram_invertible p,eventually_ge_atTop p] with N h hN
 exact (exact_scaled_monic_genus hp hN h).symm

theorem monic_genus_le_raw(p:ℕ):genusMonic p≤realCoeff (k:=2) (singleShape p) (singleShape p):=by
 unfold genusMonic
 have H:0≤∑i∈otherShapes p,(realCoeff (k:=1) (singleShape p) i)^2/realLead i:=
  sum_nonneg (fun i _=>div_nonneg (sq_nonneg _) (realLead_pos i).le)
 linarith

#print axioms exact_scaled_monic_genus
#print axioms actual_monic_genus_limit
#print axioms monic_genus_le_raw
end AdS5CFT4.Protected.SingleParticle.PlanarMonic
