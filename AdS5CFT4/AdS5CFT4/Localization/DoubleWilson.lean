import AdS5CFT4.Localization.WilsonExchange

/-! # Actual finite-N connected correlator of coincident circular loops
For two possibly unequal real sources the covariance of the *unnormalized*
eigenvalue traces is Tr(A(s+t)−A(s)A(t)). Normalized traces divide this by
N². This is a localized same-circle correlator, not a disconnected pair of
spacetime curves or a string annulus calculation. -/
open Finset Matrix MeasureTheory Real
open scoped BigOperators Matrix
noncomputable section
namespace AdS5CFT4.Localization.DoubleWilson
open WilsonExchange ExteriorWilson

def doubleTrace (N : ℕ) (s t : ℝ) :=
  (∫ x : cartan N, weylWeight x*(∑ i,exp (s*x i))*(∑ i,exp (t*x i)) ∂gaussianCartan N)/partition N

def connected (N : ℕ) (s t : ℝ) :=
  doubleTrace N s t-((N:ℝ)*wilson N s)*((N:ℝ)*wilson N t)

private theorem mark_weight {N : ℕ} (j k : Fin N) (s t : ℝ) (x : cartan N) :
    sourceWeight (mark j k s t) x=weylWeight x*exp (s*x j)*exp (t*x k) := by
  rw [sourceWeight]
  have e (i : Fin N) : exp ((mark j k s t) i*x i)=exp ((singleSource j s) i*x i)*
      exp ((singleSource k t) i*x i) := by simp [mark,add_mul,exp_add]
  simp only [e,prod_mul_distrib]
  have term (j : Fin N) (s : ℝ) : (∏ i,exp (singleSource j s i*x i))=exp (s*x j) := by
    rw [prod_eq_single j];simp [singleSource];intro i _ ij;simp [singleSource,ij];simp
  rw [term,term,mul_assoc]

theorem measured_sum (N : ℕ) (s t : ℝ) : doubleTrace N s t =
    (∑ j : Fin N,∑ k,sourceIntegral (mark j k s t))/partition N := by
  have e (x : cartan N) : weylWeight x*(∑ i,exp (s*x i))*(∑ i,exp (t*x i))=
      ∑ j,∑ k,sourceWeight (mark j k s t) x := by
    simp only [mark_weight,Finset.mul_sum,Finset.sum_mul]
    exact Finset.sum_comm
  unfold doubleTrace
  simp_rw [e]
  rw [integral_finsetSum _ (fun j _ ↦ integrable_finsetSum _ (fun k _ ↦ integrable_sourceWeight _))]
  simp only [integral_finsetSum _ (fun k _ ↦ integrable_sourceWeight _),sourceIntegral]

def exchange (N : ℕ) (s t : ℝ) (a b : Fin N) :=
  occupied N s a a*occupied N t b b-occupied N s a b*occupied N t b a

private theorem split_mark {N : ℕ} (j k : Fin N) (s t : ℝ) :
    sourceIntegral (mark j k s t)=(if j=k then sourceIntegral (singleSource j (s+t)) else 0)+
      normProduct N*(∑ p : Equiv.Perm (Fin N),exchange N s t (p j) (p k)) := by
  by_cases h : j=k
  · subst k
    have e : mark j j s t=singleSource j (s+t) := by ext i;by_cases hi : i=j <;> simp [mark,singleSource,hi]
    simp [e,exchange]
  · rw [source_orbits,if_neg h,zero_add]
    simp only [row_two h,exchange]

private theorem trace_exchange (N : ℕ) (s t : ℝ) (p : Equiv.Perm (Fin N)) :
    ∑ j,∑ k,exchange N s t (p j) (p k)=
      (occupied N s).trace*(occupied N t).trace-(occupied N s*occupied N t).trace := by
  simp_rw [Equiv.sum_comp p (exchange N s t _)]
  rw [Equiv.sum_comp p (fun a ↦ ∑ b,exchange N s t a b)]
  simp only [exchange,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,sum_sub_distrib,←Finset.mul_sum,←Finset.sum_mul]

theorem one_trace {N : ℕ} (hN : 0<N) (s : ℝ) :
    (N:ℝ)*wilson N s=(occupied N s).trace := by
  rw [wilson_orbital_trace,mul_div_cancel₀ _ (by exact_mod_cast hN.ne')]
  simp only [Matrix.trace,Matrix.diag_apply,occupied_apply,orbital]

theorem connected_exact {N : ℕ} (hN : 0<N) (s t : ℝ) :
    connected N s t=(occupied N (s+t)).trace-(occupied N s*occupied N t).trace := by
  let D := (occupied N s).trace*(occupied N t).trace-(occupied N s*occupied N t).trace
  have reorder : (∑ j,∑ k,∑ p : Equiv.Perm (Fin N),exchange N s t (p j) (p k))=
      (N.factorial:ℝ)*D := by
    calc
      _=∑ j,∑ p : Equiv.Perm (Fin N),∑ k,exchange N s t (p j) (p k) :=
        sum_congr rfl (fun _ _ ↦ sum_comm)
      _=∑ p : Equiv.Perm (Fin N),∑ j,∑ k,exchange N s t (p j) (p k) := sum_comm
      _=_ := by simp [trace_exchange,D,Fintype.card_perm];ring
  have H := measured_sum N s t
  simp_rw [split_mark,Finset.sum_add_distrib,←Finset.mul_sum] at H
  simp only [Finset.sum_ite_eq,Finset.mem_univ,if_true,reorder] at H
  have fac := (normProduct_pos N).ne'
  have hn : (N:ℝ)≠0 := by exact_mod_cast hN.ne'
  have hz := (partition_pos N).ne'
  have unit : (∑ j : Fin N,sourceIntegral (singleSource j (s+t)))/partition N=(occupied N (s+t)).trace := by
    rw [←one_trace hN,wilson];field_simp
  rw [connected,H,add_div,unit,one_trace hN,one_trace hN,partition_exact]
  field_simp [fac,Nat.factorial_ne_zero]
  dsimp [D];ring

#print axioms connected_exact
end AdS5CFT4.Localization.DoubleWilson
