import AdS5CFT4.Protected.StressTensorNormalization

/-! # Independent three-point O₂ coefficient from six literal Wick legs
There are 15 matchings of the six fields, eight with no internal legs.
All eight force one colour loop. Dividing by three separately measured
2-point normalizations gives C₂₂₂²=8/dim(g) in the reduced SO(6) tensor. -/
noncomputable section
namespace AdS5CFT4.Protected.StressWick
open Finset
def threeGraphs : Multiset (Multiset ℕ) := ↑(((matchings 3 (List.range 6)).filter viable).map
  (fun m=>(↑(m.map (fun p=>4*(p.1/2)+(p.2/2))) : Multiset ℕ)))
theorem three_graphs : (matchings 3 (List.range 6)).length=15 ∧
    threeGraphs=Multiset.replicate 8 (↑[1,2,6]:Multiset ℕ) := by decide

def rawThree (n:ℕ) (a b c:ℝ) := ∑ i:Fin n,∑ j:Fin n,∑ k:Fin n,
  (threeGraphs.map (fun es=>(es.map (fun e=>if e=1 then (if i=j then a else 0)
    else if e=2 then (if i=k then b else 0) else (if j=k then c else 0))).prod)).sum

theorem finite_three (n:ℕ) (a b c:ℝ) : rawThree n a b c=8*n*(a*b*c) := by
  unfold rawThree;rw [three_graphs.2]
  simp only [Multiset.map_replicate,Multiset.sum_replicate,Multiset.map_coe,List.map_cons,List.map_nil,
    Multiset.prod_coe,List.prod_cons,List.prod_nil,nsmul_eq_mul,mul_one]
  norm_num
  ring

def measuredOPE (n:ℕ) := rawThree n 1 1 1/(Real.sqrt (rawTwo n (1:ℝ)))^3
theorem measuredOPE_sq {n:ℕ} (h:0<n) : (measuredOPE n)^2=8/n := by
  have h0:0<(n:ℝ):=by exact_mod_cast h
  rw [measuredOPE,finite_three,finite_two]
  simp only [mul_one,one_pow,div_pow]
  rw [←pow_mul,show 3*2=2*3 by decide,pow_mul,Real.sq_sqrt (by positivity)]
  field_simp [h0.ne'] <;> ring
end AdS5CFT4.Protected.StressWick
#print axioms AdS5CFT4.Protected.StressWick.measuredOPE_sq
