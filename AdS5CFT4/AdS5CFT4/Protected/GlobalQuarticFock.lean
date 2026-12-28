import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic
/-! Genuine normal-ordered real bosonic one-mode quartic oscillator.
Use the ordinary finite-occupation coefficient representation, the
literal ladder maps and original normal-ordering of all 16 operator
words. No interaction energy shift or quartic expectation is assumed.
These finite-state matrix elements need no assertion about unbounded
operator domains on a completed Fock Hilbert space. -/
noncomputable section
namespace AdS5CFT4.Protected.GlobalQuartic
open Real Finset
open scoped BigOperators
abbrev State:=ℕ→ℝ

def basis(n:ℕ):State:=fun m=>if n=m then 1 else 0
def a(f:State):State:=fun n=>sqrt ((n:ℝ)+1)*f (n+1)
def ad(f:State):State:=fun n=>if n=0 then 0 else sqrt n * f (n-1)

theorem actual_CCR(f:State)(n:ℕ):a (ad f) n-ad (a f) n=f n:=by
 cases n with
 | zero=>simp [a,ad]
 | succ n=>
   simp only [a,ad,Nat.succ_ne_zero,if_neg,Nat.add_sub_cancel, Nat.succ_sub_one,Nat.cast_succ,if_false,←mul_assoc]
   rw [show (sqrt ((n:ℝ)+1+1)*sqrt ((n:ℝ)+1+1))=(n:ℝ)+1+1 by rw [←pow_two,sq_sqrt (by positivity)],
       show (sqrt ((n:ℝ)+1)*sqrt ((n:ℝ)+1))=(n:ℝ)+1 by rw [←pow_two,sq_sqrt (by positivity)]]
   ring

/-- Actual occupation-basis pairing, using the canonical ℓ²
matrix element against a finite-support exact basis state. -/
def read(n:ℕ)(f:State):ℝ:=∑'m:ℕ,basis n m*f m

theorem actual_read(n:ℕ)(f:State):read n f=f n:=by
 unfold read
 rw [tsum_eq_single n]
 · simp [basis]
 · intro m hm
   simp [basis,Ne.symm hm]

def creators(w:Fin 4→Bool):ℕ:=(univ.filter (fun i=>w i=true)).card

def normalWord(k:ℕ)(f:State):State:=ad^[k] (a^[4-k] f)
/-- Normal ordering of the literal fourth power: for each of its
16 ordered words, move each creator left without adding a self
contraction. The extracted number of creators is counted exactly. -/
def normalFourth(f:State):State:=fun m=>∑w:Fin 4→Bool,normalWord (creators w) f m

theorem creation_count(k:Fin 5):
 ((univ:Finset (Fin 4→Bool)).filter (fun w=>creators w=k)).card=Nat.choose 4 k:=by
 fin_cases k <;>decide

def expected(n:ℕ):ℝ:=read n (normalFourth (basis n))

lemma creators_le(w:Fin 4→Bool):creators w≤4:=by
 unfold creators
 exact (card_filter_le _ _).trans (by simp)

/-- Actual normal-order expansion into the five occupation-count
fibers, with the independently checked binomial multiplicities. -/
theorem normal_binomial(f:State)(m:ℕ):normalFourth f m=
 ∑k:Fin 5,(Nat.choose 4 k:ℝ)*normalWord k f m:=by
 unfold normalFourth
 let F: (Fin 4→Bool)→Fin 5:=fun w=>⟨creators w,by have H:=creators_le w;omega⟩
 have E:=sum_fiberwise_of_maps_to (s:= (univ:Finset (Fin 4→Bool)))
   (t:= (univ:Finset (Fin 5))) (g:=F) (fun w _=>mem_univ (F w))
   (fun w=>normalWord (creators w) f m)
 rw [←E]
 apply sum_congr rfl
 intro k _
 have H:(univ:Finset (Fin 4→Bool)).filter (fun w=>F w=k)=
      (univ:Finset (Fin 4→Bool)).filter (fun w=>creators w=(k:ℕ)):=by
   ext w
   simp only [mem_filter,mem_univ,true_and]
   exact ⟨fun h=>congrArg Fin.val h,fun h=>Fin.ext h⟩
 rw [H]
 calc
  _=∑w∈(univ:Finset (Fin 4→Bool)).filter (fun w=>creators w=(k:ℕ)),normalWord k f m:=by
   apply sum_congr rfl
   intro w hw
   rw [(mem_filter.mp hw).2]
      _=_:=by rw [sum_const,nsmul_eq_mul,creation_count]

/-- Actual two-quantum expectation and vanishing empty/single
occupation contributions in this normal-ordered convention. -/
theorem ground_expectations:expected 0=0∧expected 1=0∧expected 2=12:=by
 simp only [expected,actual_read,normal_binomial]
 norm_num [normalWord,Function.iterate_succ_apply',basis,a,ad,Fin.sum_univ_succ,Nat.choose,
   show sqrt (2:ℝ)*sqrt 2=2 by rw [←pow_two,sq_sqrt (by norm_num)]]

#print axioms actual_CCR
#print axioms actual_read
#print axioms normal_binomial
#print axioms ground_expectations
end AdS5CFT4.Protected.GlobalQuartic
