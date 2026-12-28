import AdS5CFT4.Protected.RectangleWindingLightRead
/-! Actual two-step winding across the filled rectangle edge.
Use rank N=n+2, the occupied top two levels are separate; both
the true determinant sign and Pauli collisions are checked. -/
noncomputable section
namespace AdS5CFT4.Protected.RectangleWinding.Centered
open Matrix Finset AdS5CFT4.Moduli.LLM.Ginibre
open scoped Classical

def top(n:ℕ):Fin (n+2):=⟨n+1,by omega⟩
def second(n:ℕ):Fin (n+2):=⟨n,by omega⟩
lemma top_ne(n:ℕ):top n≠second n:=by
 intro h;have H:=congrArg Fin.val h;change n+1=n at H;omega
lemma val_off(n:ℕ)(i:Fin (n+2))(h:i≠top n)(j:i≠second n):i.val<n:=by
 have A:i.val≠n+1:=fun eq=>h (Fin.ext eq)
 have B:i.val≠n:=fun eq=>j (Fin.ext eq)
 omega

def A(n K:ℕ)(z:Fin (n+2)→ℂ):ℂ:=slater (raised (occupied K) 2 (top n)) z
def B(n K:ℕ)(z:Fin (n+2)→ℂ):ℂ:=slater (raised (occupied K) 2 (second n)) z
def up(n K:ℕ):Fin (n+2)→ℕ:=raised (occupied K) 1 (top n)

lemma only_two(n:ℕ)(f:Fin (n+2)→ℂ)(van:∀i,i≠top n→i≠second n→f i=0):
 (∑i:Fin (n+2),f i)=f (top n)+f (second n):=by
 have E(i:Fin (n+2)):f i=(if i=top n then f (top n) else 0)+(if i=second n then f (second n) else 0):=by
   by_cases I:i=top n
   · subst i;simp [top_ne]
   · by_cases J:i=second n
     · subst i;simp [I]
     · simp [I,J,van i I J]
 rw [show (∑i:Fin (n+2),f i)=(∑i:Fin (n+2),((if i=top n then f (top n) else 0)+(if i=second n then f (second n) else 0))) from sum_congr rfl (fun i _=>E i),Finset.sum_add_distrib]
 simp

lemma actual_first(n K:ℕ)(z:Fin (n+2)→ℂ):
 levelTrace 1 z*slater (occupied K) z=slater (up n K) z:=by
 rw [actual_trace_row_insertion]
 rw [Finset.sum_eq_single (top n)]
 · rfl
 · intro i _ h
   have V:i.val≠n+1:=fun eq=>h (Fin.ext eq)
   apply pauli_collision _ _ _ (by decide)
   unfold allowed;omega
 · simp

theorem two_single(n K:ℕ)(z:Fin (n+2)→ℂ):
 levelTrace 2 z*slater (occupied K) z=A n K z+B n K z:=by
 rw [actual_trace_row_insertion]
 apply only_two
 intro i h j
 apply pauli_collision _ _ _ (by decide)
 unfold allowed
 have H:=val_off n i h j
 omega

lemma first_into_top(n K:ℕ):
 raised (up n K) 1 (top n)=raised (occupied K) 2 (top n):=by
 funext i
 by_cases H:i=top n <;>simp [raised,up,H,Nat.add_assoc]

lemma second_swap(n K:ℕ):
 raised (up n K) 1 (second n)=raised (occupied K) 2 (second n) ∘ Equiv.swap (top n) (second n):=by
 funext i
 by_cases H:i=top n
 · subst i
   rw [Function.comp_apply,Equiv.swap_apply_left]
   simp [raised,up,occupied,top_ne,top,second];omega
 · by_cases J:i=second n
   · subst i
     rw [Function.comp_apply,Equiv.swap_apply_right]
     simp [raised,up,occupied,top_ne,top,second];omega
   · rw [Function.comp_apply,Equiv.swap_apply_of_ne_of_ne H J]
     simp [raised,up,H,J]

lemma actual_RowSwap(n K:ℕ)(z:Fin (n+2)→ℂ):
 slater (raised (up n K) 1 (second n)) z= -B n K z:=by
 rw [second_swap]
 unfold slater B
 have E:Matrix.of (fun i j:Fin (n+2)=>z j^(raised (occupied K) 2 (second n) ∘ Equiv.swap (top n) (second n)) i)=
   (Matrix.of (fun i j:Fin (n+2)=>z j^raised (occupied K) 2 (second n) i)).submatrix (Equiv.swap (top n) (second n)) id:=rfl
 rw [E,Matrix.det_permute,Equiv.Perm.sign_swap (top_ne n)]
 simp [slater]

lemma next_collision(n K:ℕ)(i:Fin (n+2))(h:i≠top n)(j:i≠second n)(z:Fin (n+2)→ℂ):
 slater (raised (up n K) 1 i) z=0:=by
 have V:=val_off n i h j
 let l:Fin (n+2):=⟨i.val+1,by omega⟩
 have L:l≠i:=by intro e;have E:=congrArg Fin.val e;change i.val+1=i.val at E;omega
 have T:l≠top n:=by intro e;have E:=congrArg Fin.val e;change i.val+1=n+1 at E;omega
 have E:raised (up n K) 1 i l=raised (up n K) 1 i i:=by
   simp only [raised,L,if_false,if_true,up,T,h,occupied];rfl
 unfold slater
 apply Matrix.det_zero_of_row_eq L
 funext c
 change z c^(raised (up n K) 1 i l)=z c^(raised (up n K) 1 i i)
 rw [E]

theorem two_double(n K:ℕ)(z:Fin (n+2)→ℂ):
 (levelTrace 1 z)^2*slater (occupied K) z=A n K z-B n K z:=by
 rw [pow_two,mul_assoc,actual_first,actual_trace_row_insertion]
 rw [only_two n _ (fun i h j=>next_collision n K i h j z),first_into_top,actual_RowSwap]
 unfold A
 ring

#print axioms two_single
#print axioms two_double
end AdS5CFT4.Protected.RectangleWinding.Centered
