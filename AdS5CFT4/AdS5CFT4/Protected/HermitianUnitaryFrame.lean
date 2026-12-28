import AdS5CFT4.Protected.NormalLinearIsometry
/-! # An actual real Hermitian frame with unitary complexification
Diagonal entries are real. Each independent pair h<k uses
(x_hk+i x_kh)/√2 and its conjugate, giving exactly N² real variables. -/
noncomputable section
namespace AdS5CFT4.Protected.WickReal.Herm
open MvPolynomial Matrix Finset Frame
open scoped ComplexConjugate Classical
abbrev Edge (N:ℕ):=Fin N×Fin N
def s:ℂ:=((Real.sqrt 2:ℝ):ℂ)⁻¹
lemma bars:conj s=s:=by simp [s]
lemma norm_s:s*s=1/2:=by
 have t:(Real.sqrt 2:ℝ)^2=2:=Real.sq_sqrt (by norm_num)
 have b:((Real.sqrt 2:ℝ):ℂ)^2=2:=by exact_mod_cast t
 unfold s;rw [←mul_inv,←sq,b];ring
def pin {κ:Type*}[DecidableEq κ](i:κ)(v:ℂ)(a:κ):ℂ:=if a=i then v else 0
def row {N:ℕ}(e:Edge N):Edge N→ℂ:=
 if e.1=e.2 then pin e 1 else if e.1<e.2 then pin e s+pin e.swap (Complex.I*s)
 else pin e.swap s+pin e (-Complex.I*s)
lemma pin_pair {κ:Type*}[Fintype κ][DecidableEq κ](i:κ)(v:ℂ)(b:κ→ℂ):
 pairing (pin i v) b=conj v*b i:=by
 classical
 unfold pairing;simp [pin,apply_ite,ite_mul]
lemma add_pair {κ:Type*}[Fintype κ](a b c:κ→ℂ):pairing (a+b) c=pairing a c+pairing b c:=by
 simp [pairing,add_mul,sum_add_distrib]
lemma not_swap {N:ℕ}(i j:Fin N)(h:i≠j):(i,j)≠(j,i):=by simp [h]
lemma pair_read {N:ℕ}(i j:Fin N)(b:Edge N→ℂ):pairing (row (i,j)) b=
 if i=j then b (i,j) else if i<j then s*b (i,j)-Complex.I*s*b (j,i)
 else s*b (j,i)+Complex.I*s*b (i,j):=by
 simp only [row,Prod.mk.eta,Prod.swap_prod_mk]
 split_ifs <;> simp [add_pair,pin_pair,map_mul,bars] <;> ring
lemma diag_pos {N:ℕ}(e:Edge N):pairing (row e) (row e)=1:=by
 rcases e with ⟨i,j⟩
 rw [pair_read]
 rcases lt_trichotomy i j with l|l|l
 · simp [row,l,l.ne,not_swap _ _ l.ne,not_swap _ _ l.ne',pin]
   ring_nf; norm_num [Complex.I_sq];linear_combination 2*norm_s
 · subst j;simp [row,pin]
 · simp [row,l.ne',l.not_gt,not_swap _ _ l.ne',not_swap _ _ l.ne,pin]
   ring_nf; norm_num [Complex.I_sq];linear_combination 2*norm_s
lemma opposite_zero {N:ℕ}(i j:Fin N)(h:i≠j):pairing (row (i,j)) (row (j,i))=0:=by
 rw [pair_read]
 rcases lt_or_gt_of_ne h with l|l
 · simp [row,l,l.not_gt,l.ne,l.ne',not_swap _ _ l.ne,not_swap _ _ l.ne',pin]
   ring_nf <;> simp [Complex.I_sq] <;> ring
 · simp [row,l,l.not_gt,l.ne,l.ne',not_swap _ _ l.ne,not_swap _ _ l.ne',pin]
   ring_nf <;> simp [Complex.I_sq] <;> ring
lemma outside_zero {N:ℕ}(e f:Edge N)(h:e≠f)(k:e≠f.swap):row f e=0:=by
 unfold row;split_ifs <;> simp [pin,h,k]
lemma orthogonal_rows(N:ℕ):orthogonal (@row N):=by
 intro i j
 by_cases v:j=i
 · subst j;simp [diag_pos]
 · rw [if_neg v]
   obtain ⟨a,b⟩:=i
   by_cases t:j=(b,a)
   · subst j;apply opposite_zero;intro e;subst b;exact v rfl
   · have u:(a,b)≠j.swap:=by intro r;apply t;simpa using (congrArg Prod.swap r).symm
     have uu:(b,a)≠j.swap:=by intro r;apply v;simpa using (congrArg Prod.swap r).symm
     rw [pair_read,outside_zero _ _ (Ne.symm v) u,outside_zero _ _ (Ne.symm t) uu]
     split_ifs <;> ring
end AdS5CFT4.Protected.WickReal.Herm
#print axioms AdS5CFT4.Protected.WickReal.Herm.orthogonal_rows
