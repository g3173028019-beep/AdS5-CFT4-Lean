import AdS5CFT4.Protected.KKScalarBubbleWeights
import Mathlib.Topology.Algebra.InfiniteSum.Real
noncomputable section
namespace AdS5CFT4.Protected.KKScalarBubble
open Real Filter Finset
open AdS5CFT4.Protected.BulkBubbleAdS5 AdS5CFT4.Protected.S5Heat
lemma mult_nonneg(k:ℕ):0≤S5Heat.multiplicity k:=by
 have K:0≤(k:ℝ):=Nat.cast_nonneg k
 unfold S5Heat.multiplicity
 have E:0≤((k:ℝ)+2)^2-1:=by nlinarith
 have F:=mul_nonneg (sq_nonneg ((k:ℝ)+2)) E
 nlinarith
lemma green_pos_on{D r:ℝ}(H:4≤D)(R:0<r)(R1:r<1):0≤green D r:=by
 have A:r^2<1:=by nlinarith [mul_pos R (sub_pos.mpr R1)]
 have J:=mul_le_mul_of_nonneg_left A.le (show 0≤D-3 by linarith)
 have N:0≤numer D (r^2):=by unfold numer;linarith
 unfold green
 exact div_nonneg (mul_nonneg (Real.rpow_nonneg R.le _) N) (by positivity)

def dim(h:ℕ):ℝ:=2*(h:ℝ)+8
def level(r:ℝ)(h:ℕ):ℝ:=B h*green (dim h) r
def pairRow(r:ℝ)(p:ℕ×ℕ):ℝ:=S5Heat.multiplicity p.1*weight ((p.1:ℝ)+4) ((p.1:ℝ)+4) p.2*green (dim (p.1+p.2)) r
lemma pair_nonneg(r:ℝ)(R:0<r)(R1:r<1)(p:ℕ×ℕ):0≤pairRow r p:=by
 unfold pairRow
 exact mul_nonneg (mul_nonneg (mult_nonneg _) (weight_pos _ _ (by linarith [Nat.cast_nonneg (α:=ℝ) p.1]) (by linarith [Nat.cast_nonneg (α:=ℝ) p.1]) _).le) (green_pos_on (by unfold dim;linarith [Nat.cast_nonneg (α:=ℝ) (p.1+p.2)]) R R1)
lemma row_sum(r:ℝ)(R:0<r)(R1:r<1)(k:ℕ):HasSum (fun n=>pairRow r (k,n)) (S5Heat.multiplicity k*green ((k:ℝ)+4) r^2):=by
 have H:=(actual_product ((k:ℝ)+4) ((k:ℝ)+4) r (by linarith [Nat.cast_nonneg (α:=ℝ) k]) (by linarith [Nat.cast_nonneg (α:=ℝ) k]) R R1).mul_left (S5Heat.multiplicity k)
 convert H using 1
 · funext n;unfold pairRow dim;push_cast;rw [show 2*((k:ℝ)+n)+8=(k:ℝ)+4+((k:ℝ)+4)+2*n by ring];ring
 · ring
lemma diagonal(r:ℝ)(h:ℕ):(∑ p∈antidiagonal h,pairRow r p)=level r h:=by
 rw [Nat.sum_antidiagonal_eq_sum_range_succ_mk]
 calc
  _=∑ k∈range (h+1),(S5Heat.multiplicity k*weight ((k:ℝ)+4) ((k:ℝ)+4) (h-k))*green (dim h) r:=by
    apply sum_congr rfl;intro k K
    have L:k+(h-k)=h:=by have:=mem_range.mp K;omega
    unfold pairRow;rw [L]
  _=_:=by rw [←sum_mul,actual_all_weight,level]

lemma level_bound(r:ℝ)(R:0<r)(R1:r<1)(h:ℕ):
 level r h≤(r^8/(1680*π^4*(1-r^2)^3))*((h:ℝ)+5)^8*(r^2)^h:=by
 have H:0≤(h:ℝ):=Nat.cast_nonneg h
 have Q:r^2<1:=by nlinarith [mul_pos R (sub_pos.mpr R1)]
 have D:0<1-r^2:=sub_pos.mpr Q
 have A:((h:ℝ)+1)*(h+2)*(h+3)^3*(h+4)*(h+5)≤((h:ℝ)+5)^7:=by
  calc
   _≤((h:ℝ)+5)*((h:ℝ)+5)*((h:ℝ)+5)^3*((h:ℝ)+5)*((h:ℝ)+5):=by gcongr <;>linarith
   _=_:=by ring
 have J:B h≤((h:ℝ)+5)^7/(1680*π^2):=div_le_div_of_nonneg_right A (by positivity)
 have U:numer (dim h) (r^2)≤2*((h:ℝ)+5):=by unfold numer dim; nlinarith [mul_nonneg (show 0≤2*(h:ℝ)+5 by linarith) (sq_nonneg r)]
 have V:r^(dim h)=r^8*(r^2)^h:=by
  unfold dim;rw [show 2*(h:ℝ)+8=(8:ℝ)+((2*h:ℕ):ℝ) by push_cast;ring,Real.rpow_add R,show r^(8:ℝ)=r^8 by exact Real.rpow_natCast r 8,Real.rpow_natCast,pow_mul]
 have W:green (dim h) r≤(r^8*(r^2)^h)*(2*((h:ℝ)+5))/(2*π^2*(1-r^2)^3):=by
  unfold green;rw [V]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left U (by positivity)) (by positivity)
 unfold level
 calc
  _≤(((h:ℝ)+5)^7/(1680*π^2))*((r^8*(r^2)^h)*(2*((h:ℝ)+5))/(2*π^2*(1-r^2)^3)):=
   mul_le_mul J W (green_pos_on (by unfold dim;linarith) R R1) (by positivity)
  _=_:=by field_simp [Real.pi_ne_zero,D.ne'] <;>ring

lemma level_summable(r:ℝ)(R:0<r)(R1:r<1):Summable (level r):=by
 let q:=r^2
 have Q:0<q:=by unfold q;positivity
 have Q1:q<1:=by unfold q;nlinarith [mul_pos R (sub_pos.mpr R1)]
 have A:=summable_pow_mul_geometric_of_norm_lt_one 8 (by simpa [Real.norm_eq_abs,abs_of_nonneg Q.le] using Q1 : ‖q‖<1)
 have C:Summable (fun h:ℕ=>((h:ℝ)+5)^8*q^h):=by
  convert ((summable_nat_add_iff 5).mpr A).mul_right ((q^5)⁻¹) using 1
  funext h;push_cast;rw [pow_add];field_simp [(pow_pos Q 5).ne'] <;>ring
 apply (C.mul_left (r^8/(1680*π^4*(1-r^2)^3))).of_nonneg_of_le
 · intro h;unfold level B;exact mul_nonneg (by positivity) (green_pos_on (by unfold dim;linarith [Nat.cast_nonneg (α:=ℝ) h]) R R1)
 · intro h;unfold q;exact (level_bound r R R1 h).trans_eq (by ring)

/-- The full true separated singlet KK pair spectral sum, not a finite
truncation or a pointwise formal regrouping. Positive Fubini. -/
theorem actual_full_sum(r:ℝ)(R:0<r)(R1:r<1):
 Summable (fun k:ℕ=>S5Heat.multiplicity k*green ((k:ℝ)+4) r^2) ∧
 (∑' k:ℕ,S5Heat.multiplicity k*green ((k:ℝ)+4) r^2)=∑' h,level r h:=by
 let f:=pairRow r
 let fs:(Σ h:ℕ, ↥(antidiagonal h))→ℝ:=fun p=>f p.2.val
 have S(h:ℕ):(∑' p:antidiagonal h, f p.val)=level r h:=by
  rw [tsum_fintype,Finset.sum_coe_sort];exact diagonal r h
 have hn : ∀ p : (Σ h:ℕ, ↥(antidiagonal h)), 0≤fs p := fun p=>pair_nonneg r R R1 p.2.val
 have hs : ∀ h:ℕ, Summable (fun p:↥(antidiagonal h)=>fs ⟨h,p⟩) := fun h=>(hasSum_fintype _).summable
 have ht : Summable (fun h:ℕ=>∑' p:↥(antidiagonal h),fs ⟨h,p⟩) := by
  change Summable (fun h:ℕ=>∑' p:↥(antidiagonal h),f p.val)
  simp_rw [S]
  exact level_summable r R R1
 have T:Summable fs:=(summable_sigma_of_nonneg (f:=fs) hn).mpr ⟨hs,ht⟩
 let e:(Σ h:ℕ, ↥(antidiagonal h))≃ℕ×ℕ:=Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd
 have P:Summable f:=e.summable_iff.mp T
 have PP:Summable (fun k:ℕ=>∑' n:ℕ,f (k,n)):=(summable_prod_of_nonneg (fun p=>pair_nonneg r R R1 p)).mp P |>.2
 have L:∀k:ℕ,(∑' n:ℕ,f (k,n))=S5Heat.multiplicity k*green ((k:ℝ)+4) r^2:=fun k=>(row_sum r R R1 k).tsum_eq
 constructor
 · simpa only [L] using PP
 · simp_rw [←L]
   rw [←P.tsum_prod' (fun k=>(row_sum r R R1 k).summable),←e.tsum_eq f]
   change (∑' p,fs p)=∑' h,level r h
   rw [T.tsum_sigma' hs]
   simp only [fs,S]

#print axioms actual_cum
#print axioms actual_moment
#print axioms actual_all_weight
#print axioms actual_full_sum
end AdS5CFT4.Protected.KKScalarBubble
