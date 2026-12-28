import AdS5CFT4.SUSY.FullMixedTransposeParity
import AdS5CFT4.SUSY.FullMixedQuadraticFock
/-! Actual trace reversal under charge conjugation, including
the physical CAR signs: explicit selected length-three color
trace in the original finite-N mixed Fock. -/
noncomputable section
namespace AdS5CFT4.SUSY.FullMixed
open Matrix Finset
open scoped Classical

def traceThree {K L N : ℕ} (a b c : Label K L) : Mix K L N :=
    ∑ i : Fin N,∑ j : Fin N,∑ k : Fin N,
      create (a,i,j) (create (b,j,k) (create (c,k,i) (vacuum K L N)))

def reverseSign {K L : ℕ} (a b c : Label K L) : ℂ :=
    koszul a b * koszul a c * koszul b c

lemma ct_vacuum (K L N : ℕ) : colorTranspose (vacuum K L N)=vacuum K L N := by
  unfold vacuum
  rw [ct_single,map_one]
  have E : ctOcc (0:Occ K N)=0:=by ext q;simp
  rw [E]

lemma ct_create_eval {K L N : ℕ} (p : MMode K L N) (v : Mix K L N) :
    colorTranspose (create p v)=create (p.1,p.2.2,p.2.1) (colorTranspose v) :=
  congrArg (fun F : Op K L N => F v) (ct_create p)

lemma exchange_eval {K L N : ℕ} (p q : MMode K L N) (v : Mix K L N) :
    create p (create q v)=koszul p.1 q.1 • create q (create p v) :=
  congrArg (fun F : Op K L N=>F v) (creation_exchange p q)

lemma reverse_three {K L N : ℕ} (p q r : MMode K L N) (v : Mix K L N) :
    create p (create q (create r v))=
      reverseSign p.1 q.1 r.1 • create r (create q (create p v)) := by
  rw [exchange_eval p q,exchange_eval p r,map_smul,smul_smul,exchange_eval q r,smul_smul]
  rfl

theorem ct_trace_three {K L N : ℕ} (a b c : Label K L) :
    colorTranspose (traceThree (N:=N) a b c)=reverseSign a b c • traceThree c b a := by
  unfold traceThree
  simp only [map_sum,ct_create_eval,ct_vacuum,smul_sum]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro k _
  exact reverse_three (a,k,i) (b,j,k) (c,i,j) (vacuum K L N)

theorem actual_C_trace_three {K L N : ℕ} (a b c : Label K L) :
    chargeConj 3 (traceThree (N:=N) a b c)=
      (-reverseSign a b c) • traceThree c b a := by
  simp only [chargeConj,LinearMap.smul_apply,ct_trace_three,smul_smul]
  norm_num

theorem actual_three_odd_even_C {K L N : ℕ} (a : Fin L) :
    chargeConj 3 (traceThree (K:=K) (N:=N) (.inr a) (.inr a) (.inr a))=
      traceThree (.inr a) (.inr a) (.inr a) := by
  rw [actual_C_trace_three]
  norm_num [reverseSign,koszul,odd]

#print axioms actual_C_trace_three
#print axioms actual_three_odd_even_C
end AdS5CFT4.SUSY.FullMixed
