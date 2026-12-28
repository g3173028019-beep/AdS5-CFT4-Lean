import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic
open Finset
open scoped BigOperators
namespace AdS5CFT4.Moduli.SU3QuarterBPSHelicityTrace
noncomputable section
/-- n is twice spin; 2J3 weight list runs -n,-n+2,...,n. -/
def spin (n:ℕ)(f:ℝ→ℝ):ℝ:=∑ i ∈ range (n+1),f (2*(i:ℝ)-n)
def D (f:ℝ→ℝ)(x:ℝ):ℝ:=f (x+1)+f (x-1)-2*f x
/-- Relative highest twice spin n+1=2|q|; the n=0 lower spin is an
empty list. Physical angular multiplets are source input. -/
def relative(n:ℕ)(f:ℝ→ℝ):ℝ:=(-1:ℝ)^(n+1)*
 (spin (n+1) f+(∑ i ∈ range n,f (2*(i:ℝ)-n+1))-2*spin n f)
/-- COM vector multiplet: spin 1 and five scalars, four spinor doublets.
Actual (-1)^{2J3} weights (+1,-4,+6,-4,+1). -/
def com(f:ℝ→ℝ)(x:ℝ):ℝ:=f (x-2)-4*f (x-1)+6*f x-4*f (x+1)+f (x+2)
def total(n:ℕ)(f:ℝ→ℝ):ℝ:=relative n (com f)
theorem actual_weight_split(n:ℕ)(f:ℝ→ℝ):
 spin (n+1) f+(∑ i ∈ range n,f (2*(i:ℝ)-n+1))=
 ∑ i ∈ range (n+1),(f (2*(i:ℝ)-n+1)+f (2*(i:ℝ)-n-1)):=by
 let g:ℕ→ℝ:=fun i=>f (2*(i:ℝ)-n-1)
 have A:spin (n+1) f=∑ i ∈ range (n+2),g i:=by
   unfold spin;apply sum_congr rfl;intro i _
   unfold g;push_cast;congr 1;ring
 have B(m:ℕ):(∑ i ∈ range m,f (2*(i:ℝ)-n+1))=∑i ∈ range m,g (i+1):=by
   apply sum_congr rfl;intro i _;unfold g;push_cast;congr 1;ring
 rw [A,B n,sum_add_distrib,B (n+1)]
 change (∑ i ∈ range (n+2),g i)+(∑i ∈ range n,g (i+1))=
     (∑i ∈ range (n+1),g (i+1))+(∑i ∈ range (n+1),g i)
 rw [show n+2=n+1+1 by omega, sum_range_succ (f:=g) (n+1),sum_range_succ (f:=fun i=>g (i+1)) n]
 ring
theorem true_relative(n:ℕ)(f:ℝ→ℝ):relative n f=(-1:ℝ)^(n+1)*spin n (D f):=by
 unfold relative
 rw [actual_weight_split]
 unfold spin D
 rw [sum_sub_distrib,←mul_sum]
theorem true_COM(f:ℝ→ℝ)(x:ℝ):com f x=D (D f) x:=by
 unfold com D
 rw [show x+1+1=x+2 by ring,show x+1-1=x by ring,
    show x-1+1=x by ring,show x-1-1=x-2 by ring]
 ring
theorem true_total(n:ℕ)(f:ℝ→ℝ):total n f=(-1:ℝ)^(n+1)*spin n (D (D (D f))):=by
 unfold total
 rw [true_relative,show com f=D (D f) from funext (true_COM f)]
theorem sixth_stencil(k:Fin 7)(x:ℝ):
 D (D (D (fun y:ℝ=>y^k.val))) x=if k.val=6 then 720 else 0:=by
 fin_cases k <;> norm_num [D] <;>ring
theorem actual_helicity_supertrace(n:ℕ)(k:Fin 7):
 total n (fun x:ℝ=>x^k.val)/(k.val.factorial:ℝ)=
 if k.val=6 then (-1:ℝ)^(n+1)*((n:ℝ)+1) else 0:=by
 rw [true_total];unfold spin
 simp only [sixth_stencil]
 by_cases H:k.val=6
 · rw [if_pos H];simp only [H,if_pos rfl,sum_const,card_range,nsmul_eq_mul,Nat.cast_succ]
   norm_num [Nat.factorial] <;>ring
 · simp [H]
/-- Original two adjacent SU(3) root vectors, coroots equal roots in
squared-length 2 convention. Electric n1 α,n2 β, magnetic α,β. -/
def α:Fin 3→ℤ:=![1,-1,0]
def β:Fin 3→ℤ:=![0,1,-1]
def DSZ(n1 n2:ℤ):ℤ:=∑ i:Fin 3,(n1*α i*β i-n2*β i*α i)
theorem actual_DSZ(n1 n2:ℤ):DSZ n1 n2=n2-n1:=by
 norm_num [DSZ,α,β,Fin.sum_univ_three] <;>ring

def jump(n:ℕ):ℝ:= -(total n (fun x:ℝ=>x^6)/((6:ℕ).factorial:ℝ))
theorem physical_jump(n:ℕ)(n1 n2:ℤ)(h:(DSZ n1 n2).natAbs=n+1):
 jump n=(-1:ℝ)^((DSZ n1 n2).natAbs+1)*((DSZ n1 n2).natAbs:ℝ):=by
 have E:total n (fun x=>x^6)/((6:ℕ).factorial:ℝ)=(-1:ℝ)^(n+1)*((n:ℝ)+1):=by
   simpa using actual_helicity_supertrace n (6:Fin 7)
 unfold jump
 rw [E,h,Nat.cast_succ,pow_succ]
 ring
#print axioms actual_weight_split
#print axioms true_total
#print axioms sixth_stencil
#print axioms actual_helicity_supertrace
#print axioms actual_DSZ
#print axioms physical_jump
end
end AdS5CFT4.Moduli.SU3QuarterBPSHelicityTrace
