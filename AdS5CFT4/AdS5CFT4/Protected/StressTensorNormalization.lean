import AdS5CFT4.Protected.StressTensorFreeFour
import AdS5CFT4.Gauge.AnomalyLedger

/-! # Match the measured stress-tensor normalization to the finite-rank Weyl anomaly
Use the actual connected Gaussian two-point Wick contractions of each O₂,
and the independently counted free Weyl anomaly for the same adjoint colour
space. U(N) retains N² colours, traceless SU(N) retains N²−1. -/
noncomputable section
namespace AdS5CFT4.Protected.StressWick
open AdS5CFT4.Gauge.Anomaly
variable {K:Type*} [Field K] [CharZero K]

def twoGraphs : Multiset (Multiset ℕ) := ↑(((matchings 2 (List.range 4)).filter viable).map
  (fun m=>(↑(m.map (fun p=>4*(p.1/2)+(p.2/2))) : Multiset ℕ)))

lemma two_graphs : twoGraphs=Multiset.replicate 2 (↑[1,1]:Multiset ℕ) := by decide

def rawTwo (n:ℕ) (g:K) := ∑ i:Fin n,∑ j:Fin n,
    (twoGraphs.map (fun es=>(es.map (fun _=>(if i=j then g else 0))).prod)).sum

theorem finite_two (n:ℕ) (g:K) : rawTwo n g=2*(n:K)*g^2 := by
  unfold rawTwo;rw [two_graphs]
  simp only [Multiset.map_replicate,Multiset.sum_replicate,Multiset.map_coe, List.map_cons,List.map_nil,
    Multiset.prod_coe,List.prod_cons,List.prod_nil,nsmul_eq_mul,Nat.cast_ofNat,mul_one]
  have h (i j:Fin n) : (2:K)*(if i=j then g else 0)*(if i=j then g else 0)=if i=j then 2*g^2 else 0 := by
    by_cases hh:i=j <;> simp [hh] <;> ring
  simp_rw [←mul_assoc,h];simp;ring

def free (invC X Y:K) := 1+X^2+Y^2+invC*(X+Y+X*Y)

theorem measured_free {n:ℕ} (hn:0<n) (g:ℕ→K) (ha:g 1*g 11≠0) :
    rawFour n g/(rawTwo n (g 1)*rawTwo n (g 11))=
      free ((4:K)/n) (g 2*g 7/(g 1*g 11)) (g 3*g 6/(g 1*g 11)) := by
  rw [finite_two,finite_two]
  have dd:2*(n:K)*g 1^2*(2*(n:K)*g 11^2)=(2*(n:K))^2*(g 1*g 11)^2:=by ring
  rw [dd];exact reduced_free hn g ha

theorem linked_anomaly (n:ℕ) : (4:ℂ)/n=((freeC n:ℚ):ℂ)⁻¹ := by
  rw [(free_count n).2];push_cast;rw [inv_div]

theorem su_free {N:ℕ} (hN:2≤N) (g:ℕ→ℂ) (ha:g 1*g 11≠0) :
    adjointDim N+1=N^2 ∧
    rawFour (adjointDim N) g/(rawTwo (adjointDim N) (g 1)*rawTwo (adjointDim N) (g 11))=
      free ((freeC (adjointDim N):ℚ):ℂ)⁻¹ (g 2*g 7/(g 1*g 11)) (g 3*g 6/(g 1*g 11)) := by
  have h:=actual_adjoint_rank N (by omega)
  have h0:0<adjointDim N:=by nlinarith [Nat.zero_le (adjointDim N)]
  exact ⟨h,(measured_free h0 g ha).trans (by rw [linked_anomaly])⟩

end AdS5CFT4.Protected.StressWick
#print axioms AdS5CFT4.Protected.StressWick.su_free
