import AdS5CFT4.SUSY.SingletonIndexWeights
import AdS5CFT4.SUSY.SingletonThermalCharacter
/-! Ordinary thermal—not graded—one-color S³ character with a
single R-charge chemical potential. The actual exterior
occupation Cartan generator is twice the physical plane
rotation charge. Negative charge is weighted positively as
a state, not removed by an index. -/
noncomputable section
namespace AdS5CFT4.Moduli.ChargedLetters
open Real Finset
open AdS5CFT4.SUSY.Singleton AdS5CFT4.SUSY.Singleton.IndexDifferential
open AdS5CFT4.SUSY.IndexQ

def charge2(s:Finset (Fin 4)):ℤ:=∑a∈s,-spinW a 0
def exteriorWeight(d:ℕ)(γ:ℝ):ℝ:=
  ∑s∈(Finset.univ:Finset (Fin 4)).powersetCard d,exp (γ*(charge2 s:ℝ))
def weight0(γ:ℝ):ℝ:=1
def weight1(γ:ℝ):ℝ:=2*exp γ+2*exp (-γ)
def weight2(γ:ℝ):ℝ:=exp (2*γ)+4+exp (-2*γ)

theorem actual_slice_weight{a b c:ℕ}(t:Slice a b c):
    (2:ℂ) • energy (basis t.1)=((2+a+b:ℕ):ℂ) • basis t.1 ∧
      rOperator 0 (basis t.1)=(charge2 ((sliceEquiv a b c t).2.2.1):ℂ) • basis t.1:=by
  constructor
  · rw [energy2_read]
    unfold e2
    rw [t.2.1,t.2.2.1]
    push_cast
    rfl
  · rw [r_charge_read]
    rfl

def rawExterior(d:ℕ)(γ:ℝ):ℝ:=∑s:{s:Finset (Fin 4)//s.card=d},exp (γ*(charge2 s.1:ℝ))
theorem rawExterior_eq(d:ℕ)(γ:ℝ):rawExterior d γ=exteriorWeight d γ:=by
  have S:(Finset.univ:Finset (Finset (Fin 4))).filter (fun s=>s.card=d)=(Finset.univ:Finset (Fin 4)).powersetCard d:=by
    ext s;simp
  unfold rawExterior exteriorWeight
  rw [←S,←Finset.sum_subtype_eq_sum_filter,Finset.subtype_univ]

theorem exact_exterior_weights(γ:ℝ):
    exteriorWeight 0 γ=weight0 γ ∧ exteriorWeight 1 γ=weight1 γ ∧
    exteriorWeight 2 γ=weight2 γ ∧ exteriorWeight 3 γ=weight1 γ ∧ exteriorWeight 4 γ=weight0 γ:=by
  have E0:(Finset.univ:Finset (Fin 4)).powersetCard 0={∅}:=by decide
  have E1:(Finset.univ:Finset (Fin 4)).powersetCard 1={{0},{1},{2},{3}}:=by decide
  have E2:(Finset.univ:Finset (Fin 4)).powersetCard 2={{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}}:=by decide
  have E3:(Finset.univ:Finset (Fin 4)).powersetCard 3={{0,1,2},{0,1,3},{0,2,3},{1,2,3}}:=by decide
  have E4:(Finset.univ:Finset (Fin 4)).powersetCard 4={{0,1,2,3}}:=by decide
  unfold exteriorWeight weight0 weight1 weight2
  rw [E0,E1,E2,E3,E4]
  constructor
  · simp [charge2]
  constructor
  · simp [charge2,spinW]
    ring
  constructor
  · rw [Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_singleton]
    rw [show charge2 ({0,1}:Finset (Fin 4))= -2 by decide,show charge2 ({0,2}:Finset (Fin 4))=0 by decide,
      show charge2 ({0,3}:Finset (Fin 4))=0 by decide,show charge2 ({1,2}:Finset (Fin 4))=0 by decide,
      show charge2 ({1,3}:Finset (Fin 4))=0 by decide,show charge2 ({2,3}:Finset (Fin 4))=2 by decide]
    norm_num
    rw [show γ*2=2*γ by ring]
    ring
  constructor
  · rw [Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_singleton]
    rw [show charge2 ({0,1,2}:Finset (Fin 4))= -1 by decide,show charge2 ({0,1,3}:Finset (Fin 4))= -1 by decide,
      show charge2 ({0,2,3}:Finset (Fin 4))=1 by decide,show charge2 ({1,2,3}:Finset (Fin 4))=1 by decide]
    push_cast;ring
  · simp [charge2,spinW]

/-- This is the trace over the explicit finite slice equivalence
of all actual physical occupations with fixed a,b,d. -/
def sliceWeight(a b d:ℕ)(γ:ℝ):ℝ:=
  ∑x:Fin (a+1)×Fin (b+1)×{s:Finset (Fin 4)//s.card=d},
    exp (γ*(charge2 x.2.2.1:ℝ))

theorem actual_slice_trace(a b d:ℕ)(γ:ℝ):
    sliceWeight a b d γ=(a+1:ℝ)*(b+1:ℝ)*exteriorWeight d γ:=by
  unfold sliceWeight
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  rw [←rawExterior_eq]
  unfold rawExterior
  ring

def bosonShell(y γ:ℝ)(n:ℕ):ℝ:=
  (sliceWeight n n 2 γ*y^2+(sliceWeight (n+2) n 0 γ+sliceWeight n (n+2) 4 γ)*y^4)*(y^2)^n
def fermionShell(y γ:ℝ)(n:ℕ):ℝ:=
  (sliceWeight (n+1) n 1 γ+sliceWeight n (n+1) 3 γ)*y^3*(y^2)^n

theorem literal_charged_shells(y γ:ℝ)(n:ℕ):
    bosonShell y γ n=((n+1:ℝ)^2*weight2 γ*y^2+2*(n+1)*(n+3)*y^4)*(y^2)^n ∧
    fermionShell y γ n=2*(n+1:ℝ)*(n+2)*weight1 γ*y^3*(y^2)^n:=by
  obtain ⟨A,B,C,D,E⟩:=exact_exterior_weights γ
  constructor
  · unfold bosonShell
    rw [actual_slice_trace,actual_slice_trace,actual_slice_trace,A,C,E]
    simp [weight0]
    push_cast
    ring <;>simp
  · unfold fermionShell
    rw [actual_slice_trace,actual_slice_trace,B,D]
    push_cast
    ring

#print axioms actual_slice_weight
#print axioms exact_exterior_weights
#print axioms literal_charged_shells
end AdS5CFT4.Moduli.ChargedLetters
