import AdS5CFT4.SUSY.FreeCurrentRows

/-! Independent Euclidean coefficient read of the crossed
identity at external dimension two. Reuse the actual positive
Taylor/factorial telescope for the lower-twist collinear seed,
but now the odd k=ℓ+1 subseries and one true collinear
Casimir weight k(k+1) are essential. The proof consists of
finite coefficient recurrences; it does not commute a
derivative with an unspecified OPE. -/
noncomputable section
namespace AdS5CFT4.SUSY.LorentzInversion.Euclidean
open Finset FreeCurrents
open TwistFour

def oddBand(n i:ℕ):ℝ:=if 2*i+1≤n then val (2*i+1) (n-(2*i+1)) else 0
def oddEnd(n i:ℕ):ℝ:=if 2*i+1≤n then FreeCurrents.carry (2*i+1) (n-(2*i+1)) else 0

lemma odd_adjacent(n i:ℕ):oddBand n i=oddEnd n i-oddEnd n (i+1):=by
 by_cases h:2*i+1≤n
 · by_cases g:2*(i+1)+1≤n
   · simp only [oddBand,oddEnd,if_pos h,if_pos g]
     rw [show n-(2*i+1)=n-(2*(i+1)+1)+2 by omega,slide,
       show 2*i+1+2=2*(i+1)+1 by omega]
   · simp only [oddBand,oddEnd,if_pos h,if_neg g,sub_zero]
     rcases (show n-(2*i+1)=0∨n-(2*i+1)=1 by omega) with H|H
     · rw [H,end0]
     · rw [H,end1]
 · simp [oddBand,oddEnd,h,show ¬2*(i+1)+1≤n by omega]

lemma first_odd_carry(j:ℕ):FreeCurrents.carry 1 j=1:=by
 simp only [FreeCurrents.carry,show 1+j≠0 by omega,if_false,B]
 rw [show 1+j=j+1 by omega,show 2*1+j+1=j+3 by omega,
  show j+3=(j+2)+1 by omega,fs (j+2),fs (j+1),fs j]
 push_cast
 field_simp [(fp j).ne'] <;>ring

lemma odd_row(n:ℕ):∑i∈range (n+1),oddBand n i=if n=0 then 0 else 1:=by
 have T(j:ℕ):∑i∈range j,oddBand n i=oddEnd n 0-oddEnd n j:=by
  induction j with
  | zero=>simp
  | succ j ih=>rw [sum_range_succ,ih,odd_adjacent];ring
 rw [T]
 simp only [oddEnd,show ¬2*(n+1)+1≤n by omega,if_false,sub_zero]
 cases n with
 | zero=>norm_num
 | succ n=>simp [first_odd_carry]

def weightedBand(n i:ℕ):ℝ:=(2*i+1:ℝ)*(2*i+2)*oddBand n i

lemma val_casimir_step(k j:ℕ):
 (k:ℝ)*(k+1)*val k (j+1)=
 ((k+j+1:ℝ)*(k+j+2))*val k (j+1)-(k+j+1:ℝ)^2*val k j:=by
 unfold FreeCurrents.val
 rw [step_j]
 field_simp <;>ring

/-- Literal coefficient action of z²[(1−z)∂²−∂] on the
actual holomorphic Gauss series. The previous row subtracts
n² times the coefficient of the previous exponent. -/
theorem weighted_step(n i:ℕ):
 weightedBand (n+1) i=((n+1:ℝ)*(n+2))*oddBand (n+1) i-((n+1:ℝ)^2)*oddBand n i:=by
 by_cases h:2*i+1≤n
 · simp only [weightedBand,oddBand,if_pos h,if_pos (by omega:2*i+1≤n+1)]
   let k:=2*i+1
   let j:=n-k
   have N:n=k+j:=by unfold j k;omega
   have E:n+1-(2*i+1)=j+1:=by dsimp [j,k];omega
   have Ek:(k:ℝ)=2*(i:ℝ)+1:=by unfold k;push_cast;rfl
   have Ek1:(k:ℝ)+1=2*(i:ℝ)+2:=by rw [Ek];ring
   rw [E,←Ek,←Ek1]
   change (k:ℝ)*(k+1)*val k (j+1)=
    ((n+1:ℝ)*(n+2))*val k (j+1)-(n+1:ℝ)^2*val k j
   rw [N]
   push_cast
   exact val_casimir_step k j
 · by_cases g:2*i+1≤n+1
   · simp only [weightedBand,oddBand,if_pos g,if_neg h,mul_zero,sub_zero]
     have N:n=2*i:=by omega
     rw [N];push_cast;ring
   · simp [weightedBand,oddBand,g,h]

def rowValue(n:ℕ):ℝ:=(n:ℝ)+(if n=1 then 1 else 0)

theorem weighted_row(n:ℕ):∑i∈range (n+1),weightedBand n i=rowValue n:=by
 cases n with
 | zero=>simp [weightedBand,oddBand,rowValue]
 | succ n=>
  simp_rw [weighted_step]
  rw [sum_sub_distrib,←mul_sum,←mul_sum,odd_row,
   show n+1+1=n+1+1 from rfl,sum_range_succ (fun i=>oddBand n i)]
  rw [odd_row,show oddBand n (n+1)=0 by simp [oddBand,show ¬2*(n+1)+1≤n by omega],add_zero]
  cases n <;>simp [rowValue] <;>ring

#print axioms odd_row
#print axioms val_casimir_step
#print axioms weighted_step
#print axioms weighted_row
end AdS5CFT4.SUSY.LorentzInversion.Euclidean
