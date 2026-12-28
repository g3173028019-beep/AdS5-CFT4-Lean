import AdS5CFT4.Localization.IndexHaarRankMonotone

/-! Explicit finite winding multiplicity vector as a true trace word,
with its independent cycle factorial and positive charge. -/
namespace AdS5CFT4.Localization.IndexHaarStable
open Finset

def multiWord : (K:ℕ) → (Fin K→ℕ) → List ℕ
  | 0,_ => []
  | K+1,m => List.replicate (m (Fin.last K)) (K+1) ++ multiWord K (fun i=>m i.castSucc)

theorem multi_bounds (K:ℕ) (m:Fin K→ℕ) : ∀ l∈multiWord K m,0<l ∧ l≤K := by
  induction K with
  | zero => simp [multiWord]
  | succ K ih =>
    intro l hl
    simp only [multiWord,List.mem_append,List.mem_replicate] at hl
    rcases hl with ⟨_,rfl⟩|hl
    · omega
    · have H := ih (fun i=>m i.castSucc) l hl
      omega

theorem multi_charge (K:ℕ) (m:Fin K→ℕ) :
    (multiWord K m).sum=∑ i:Fin K,(i.val+1)*m i := by
  induction K with
  | zero => simp [multiWord]
  | succ K ih =>
    rw [multiWord,List.sum_append,List.sum_replicate,ih,Fin.sum_univ_castSucc]
    simp <;> ring

theorem multi_trace (K:ℕ) (m:Fin K→ℕ) {N:ℕ} (x:Fin N→ℝ) :
    traceWord (multiWord K m) x=∏ i:Fin K,(IndexHaar.holD (i.val+1) x)^(m i) := by
  induction K with
  | zero => simp [multiWord,traceWord]
  | succ K ih =>
    unfold traceWord at *
    rw [multiWord,List.map_append,List.prod_append,List.map_replicate,List.prod_replicate,ih,
      Fin.prod_univ_castSucc]
    simp [mul_comm]

theorem cycle_replicate_append (k r:ℕ) (L:List ℕ) (h:k∉L) :
    cycleWeight (List.replicate r k++L)=(k:ℂ)^r*(r.factorial:ℂ)*cycleWeight L := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [List.replicate_succ,List.cons_append,cycleWeight,ih]
    simp [List.count_append,List.count_replicate,List.count_eq_zero_of_not_mem h,
      pow_succ,Nat.factorial_succ]
    ring

theorem multi_cycle (K:ℕ) (m:Fin K→ℕ) :
    cycleWeight (multiWord K m)=∏ i:Fin K,((i.val+1:ℕ):ℂ)^(m i)*((m i).factorial:ℂ) := by
  induction K with
  | zero => simp [multiWord,cycleWeight]
  | succ K ih =>
    rw [multiWord,cycle_replicate_append,ih,Fin.prod_univ_castSucc]
    · simp [mul_comm,Nat.cast_succ]
    · intro h
      have H:=multi_bounds K (fun i=>m i.castSucc) (K+1) h
      omega

#print axioms multi_trace
#print axioms multi_cycle
end AdS5CFT4.Localization.IndexHaarStable
