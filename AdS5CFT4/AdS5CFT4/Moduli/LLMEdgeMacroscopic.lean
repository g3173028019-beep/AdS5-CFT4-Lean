import AdS5CFT4.Moduli.LLMSeparatedBands
import Mathlib.Data.Nat.Factorial.BigOperators
/-! An arbitrary finite system of macroscopic black bands, not a
rectangular special case: squared transition strengths per m^k tend to
k times the sum of the kth powers of the respective outer/inner level
locations. Exact Pauli quantities at each finite m precede the limit. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.Edge
open Real Finset Filter
open scoped Topology BigOperators
theorem rising_product(n k:ℕ):upWeight n k=∏j∈range k,((n+1+j:ℕ):ℝ):=by
  unfold upWeight;rw [div_eq_iff (by positivity),←Nat.cast_prod];symm;exact_mod_cast
    ((Nat.mul_comm _ _).trans (by rw [←Nat.ascFactorial_eq_prod_range,Nat.factorial_mul_ascFactorial]))
theorem layer_limit {b:ℕ}(hb:0<b)(k:ℕ):
    Tendsto (fun m:ℕ↦layer (b*m) k/(m:ℝ)^k) atTop (𝓝 ((k:ℝ)*(b:ℝ)^k)):=by
  have one(r j:ℕ):Tendsto (fun m:ℕ↦((b*m-k+r+1+j:ℕ):ℝ)/m) atTop (𝓝 (b:ℝ)):=by
    have conv:=(tendsto_const_div_atTop_nhds_zero_nat (𝕜:=ℝ) ((r:ℝ)+1+j-k)).const_add (b:ℝ)
    simp only [add_zero] at conv
    apply conv.congr';filter_upwards [eventually_gt_atTop k] with m mk
    have nz:(m:ℝ)≠0:=by exact_mod_cast (Nat.zero_lt_of_lt mk).ne'
    have le:k≤b*m:=mk.le.trans (Nat.le_mul_of_pos_left m hb)
    push_cast [Nat.cast_sub le];field_simp;ring
  have packet(r:ℕ):Tendsto (fun m:ℕ↦upWeight (b*m-k+r) k/(m:ℝ)^k) atTop (𝓝 ((b:ℝ)^k)):=by
    have e:=tendsto_finsetProd (range k) (fun j _↦one r j)
    simpa [rising_product,prod_div_distrib] using e
  have final:=tendsto_finsetSum (range k) (fun r _↦packet r)
  simpa [layer,sum_div,nsmul_eq_mul] using final

def collection {ι:Type*}(I:Finset ι)(a b:ι→ℕ)(m:ℕ):Finset ℕ:=I.biUnion (fun i↦Ico (a i*m) (b i*m))
theorem after_scale {r s m k:ℕ}(h:r<s)(hm:k≤m):r*m+k≤s*m:=by
  calc r*m+k≤r*m+m:=Nat.add_le_add_left hm _
       _=(r+1)*m:=by rw [Nat.add_mul,one_mul]
       _≤s*m:=Nat.mul_le_mul_right m h
theorem family_at {ι:Type*} [DecidableEq ι] (I:Finset ι)(a b:ι→ℕ)(k m:ℕ)(hm:k≤m)
    (width:∀i∈I,a i<b i)(gap:∀i∈I,∀j∈I,i≠j→b i<a j ∨ b j<a i):
    plusStrength (collection I a b m) k=∑i∈I,layer (b i*m) k ∧
    minusStrength (collection I a b m) k=∑i∈I,if a i=0 then 0 else layer (a i*m) k:=by
  have pair(i j:ι)(hi:i∈I)(hj:j∈I)(ne:i≠j):separated (Ico (a i*m) (b i*m)) (Ico (a j*m) (b j*m)) k:=by
    rcases gap i hi j hj ne with l|r
    · exact separated_intervals (after_scale l hm)
    · have e:separated (Ico (a j*m) (b j*m)) (Ico (a i*m) (b i*m)) k:=separated_intervals (after_scale r hm)
      exact ⟨e.1.symm,e.2.2,e.2.1⟩
  obtain ⟨p,q⟩:=union_set I (fun i↦Ico (a i*m) (b i*m)) k (fun i hi j hj ne↦pair i j hi hj ne)
  constructor
  · rw [collection,p];exact sum_congr rfl (fun i hi↦band_up (after_scale (width i hi) hm))
  · rw [collection,q];apply sum_congr rfl;intro i hi
    split_ifs with lo
    · rw [lo,zero_mul,disk_down]
    · exact band_down (after_scale (width i hi) hm) (hm.trans (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero lo)))
theorem multi_edge_limit {ι:Type*} [DecidableEq ι] (I:Finset ι)(a b:ι→ℕ){k:ℕ}(hk:0<k)
    (width:∀i∈I,a i<b i)(gap:∀i∈I,∀j∈I,i≠j→b i<a j ∨ b j<a i):
    Tendsto (fun m:ℕ↦plusStrength (collection I a b m) k/(m:ℝ)^k) atTop (𝓝 ((k:ℝ)*∑i∈I,(b i:ℝ)^k)) ∧
    Tendsto (fun m:ℕ↦minusStrength (collection I a b m) k/(m:ℝ)^k) atTop (𝓝 ((k:ℝ)*∑i∈I,(a i:ℝ)^k)):=by
  have p:=tendsto_finsetSum I (fun i hi↦layer_limit (Nat.zero_lt_of_lt (width i hi)) k)
  have point(i:ι):Tendsto (fun m:ℕ↦(if a i=0 then 0 else layer (a i*m) k)/(m:ℝ)^k) atTop (𝓝 ((k:ℝ)*(a i:ℝ)^k)):=by
    by_cases h:a i=0
    · simp [h,zero_pow hk.ne']
    · simpa [h] using layer_limit (Nat.pos_of_ne_zero h) k
  have q:=tendsto_finsetSum I (fun i _↦point i)
  rw [←mul_sum] at p q
  constructor
  · apply p.congr';filter_upwards [eventually_ge_atTop k] with m hm
    rw [(family_at I a b k m hm width gap).1,sum_div]
  · apply q.congr';filter_upwards [eventually_ge_atTop k] with m hm
    rw [(family_at I a b k m hm width gap).2,sum_div]
#print axioms family_at
#print axioms multi_edge_limit
end AdS5CFT4.Moduli.LLM.Edge
