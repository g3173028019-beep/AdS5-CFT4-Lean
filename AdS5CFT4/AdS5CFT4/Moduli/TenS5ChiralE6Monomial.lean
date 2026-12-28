import AdS5CFT4.Moduli.TenS5ChiralE6ChiralSlots
noncomputable section
namespace AdS5CFT4.Moduli.ChiralE6
open Matrix Finset
open scoped Matrix BigOperators
section Generic
variable {ι:Type*}[Fintype ι][DecidableEq ι]
def mono(f:ι→ι)(w:ι→ℝ):Matrix ι ι ℝ:=fun i j=>if i=f j then w j else 0
lemma actual_mono_mul(f g:ι→ι)(w v:ι→ℝ):mono f w*mono g v=mono (f∘g) (fun j=>w (g j)*v j):=by
 ext i j;rw [Matrix.mul_apply];unfold mono;rw [sum_eq_single (g j)]
 · simp [Function.comp_apply,ite_mul]
 · intro k _ hk;simp [hk]
 · simp
lemma actual_mono_id(w:ι→ℝ):mono id w=diagonal w:=by ext i j;by_cases h:i=j <;>simp [mono,Matrix.diagonal,h]
lemma actual_mono_transpose(f:ι→ι)(w:ι→ℝ)(H:∀n,f (f n)=n):(mono f w)ᵀ=mono f (fun j=>w (f j)):=by
 ext i j;change (if j=f i then w i else 0)=(if i=f j then w (f j) else 0)
 by_cases h:i=f j
 · have hj:j=f i:=by rw [h,H]
   rw [if_pos hj,if_pos h];exact congrArg w h
 · have hj:j≠f i:=by intro J;apply h;rw [J,H]
   rw [if_neg hj,if_neg h]
/-- Actual matrix norm contractions, exploiting monomial support rather
than evaluating cubic-size component sums. -/
lemma actual_mono_frob(f:ι→ι)(w:ι→ℝ):((mono f w)*(mono f w)ᵀ).trace=∑j:ι,(w j)^2:=by
 change (∑i:ι,∑j:ι,mono f w i j*mono f w i j)=_
 rw [sum_comm];apply sum_congr rfl;intro j _;rw [sum_eq_single (f j)]
 · simp [mono,pow_two]
 · intro i _ hi;simp [mono,hi]
 · simp
lemma actual_frob_input(f:ι→ι)(w P:ι→ℝ):(mono f w*diagonal P*(mono f w)ᵀ).trace=∑j:ι,P j*(w j)^2:=by
 change (∑i:ι,∑j:ι,(mono f w*diagonal P) i j*mono f w i j)=_
 simp only [Matrix.mul_diagonal];rw [sum_comm];apply sum_congr rfl;intro j _;rw [sum_eq_single (f j)]
 · simp [mono,pow_two] <;>ring
 · intro i _ hi;simp [mono,hi]
 · simp
lemma actual_frob_output(f:ι→ι)(w P:ι→ℝ):(mono f w*(mono f w)ᵀ*diagonal P).trace=∑j:ι,P (f j)*(w j)^2:=by
 change (∑i:ι,(mono f w*(mono f w)ᵀ*diagonal P) i i)=_
 simp only [Matrix.mul_diagonal]
 have E(i:ι):((mono f w)*(mono f w)ᵀ) i i * P i=(∑j:ι,mono f w i j*mono f w i j)*P i:=by simp only [Matrix.mul_apply,Matrix.transpose_apply]
 simp_rw [E,sum_mul]
 rw [sum_comm];apply sum_congr rfl;intro j _;rw [sum_eq_single (f j)]
 · simp [mono,pow_two] <;>ring
 · intro i _ hi;simp [mono,hi]
 · simp
end Generic
abbrev M27:=Matrix Idx Idx ℝ
def X:M27:=mono xPartner (fun n=>(xSign n:ℝ))
def supportReal(n:Idx):ℝ:=(xSupp n:ℤ)
def P:M27:=diagonal supportReal
def ordinaryJ(g:Pair15):M27:=mono (jPartner g) (fun n=>(jSign g n:ℝ))
lemma actual_Xtranspose:Xᵀ=X:=by
 unfold X;rw [actual_mono_transpose _ _ (fun n=>(cert_x_props n).1)]
 have E:(fun n=>((xSign (xPartner n):ℤ):ℝ))=(fun n=>((xSign n:ℤ):ℝ)):=by funext n;rw [(cert_x_props n).2.1]
 rw [E]
lemma actual_Xsquare:X*X=P:=by
 unfold X P;rw [actual_mono_mul]
 have E:xPartner∘xPartner=id:=by funext n;exact (cert_x_props n).1
 have C:(fun n=>((xSign (xPartner n):ℤ):ℝ)*(xSign n:ℝ))=supportReal:=by
   funext n;unfold supportReal
   have H:xSign (xPartner n)*xSign n=xSupp n:=by rw [(cert_x_props n).2.1,←pow_two,(cert_x_props n).2.2]
   exact_mod_cast H
 rw [E,C,actual_mono_id]
/-- Six disjoint signed symmetric links, physical canonical 27 trace
from ascending basis normalized in actual_cross_read. -/
theorem actual_Xnorm:(X*X).trace=12:=by
 rw [actual_Xsquare];unfold P;rw [Matrix.trace_diagonal];unfold supportReal;exact_mod_cast cert_x_count
lemma actual_Jtranspose(g:Pair15):(ordinaryJ g)ᵀ= -ordinaryJ g:=by
 unfold ordinaryJ;rw [actual_mono_transpose _ _ (cert_j_invol g)]
 ext i j;have H:((jSign g (jPartner g j):ℤ):ℝ)= -(jSign g j:ℝ):=by exact_mod_cast (cert_j_sign g j).1
 by_cases h:i=jPartner g j <;>simp [mono,h,H]
lemma cert_Jnorm(g:Pair15):(∑n:Idx,(jSign g n)^2)=12:=by fin_cases g <;>decide
lemma actual_Jnorm(g:Pair15):(ordinaryJ g*(ordinaryJ g)ᵀ).trace=12:=by unfold ordinaryJ;rw [actual_mono_frob];exact_mod_cast cert_Jnorm g
lemma actual_Jtrace(g:Pair15):(ordinaryJ g*ordinaryJ g).trace= -12:=by
 have H:=actual_Jnorm g;rw [actual_Jtranspose,Matrix.mul_neg,Matrix.trace_neg] at H;linarith
#print axioms actual_mono_mul
#print axioms actual_frob_input
#print axioms actual_frob_output
#print axioms actual_Xtranspose
#print axioms actual_Xsquare
#print axioms actual_Xnorm
#print axioms actual_Jtrace
end AdS5CFT4.Moduli.ChiralE6
