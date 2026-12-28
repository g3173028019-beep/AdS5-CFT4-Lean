import AdS5CFT4.Perturbative.SO6TransferRTT
/-! # Closing the concrete six-colour transfer row on actual color traces.
The ordinary crossing, identity-mark and **metric trace-mark** are
three distinct color ribbon contractions. The nonzero K contribution
is derived before closing the color trace, unlike the isotropic XXX
subsector where the metric mark drops out. -/
namespace AdS5CFT4.Perturbative.SO6R
open Matrix Finset
open scoped BigOperators Kronecker
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
variable {K ι:Type*} [CommRing K] [Fintype ι] [DecidableEq ι]
abbrev Word:=List F
abbrev Color (ι K:Type*):=Matrix ι ι K
abbrev Strip (ι K:Type*):=Matrix (F×ι) (F×ι) K
def rowWord : (n:ℕ)→Row n→Word
  | 0,_=>[]
  | n+1,x=>x.1::rowWord n x.2
@[simp] theorem length_rowWord (n:ℕ) (x:Row n):(rowWord n x).length=n:=by induction n <;>simp_all [rowWord]
def chain {A:Type*} [Monoid A] (M:F→A):Word→A
  | []=>1
  | p::s=>M p*chain M s
@[simp] theorem chain_append {A:Type*} [Monoid A] (M:F→A) (u v:Word):
    chain M (u++v)=chain M u*chain M v:=by induction u with
    | nil=>simp [chain]
    | cons p u H=>simp [chain,H,mul_assoc]
def colorV (M:F→Color ι K) (u:K) (p:F):Strip ι K:=∑q:F,(vertex u p q)⊗ₖ(M q)
theorem row_contraction (M:F→Color ι K) (u:K) (n:ℕ) (x:Row n):
    chain (colorV M u) (rowWord n x)=∑y:Row n,(monoAt u n x y)⊗ₖ(chain M (rowWord n y)):=by
  induction n with
  | zero=>
    change (1:Strip ι K)=∑_:Unit,(1:Aux K)⊗ₖ(1:Color ι K)
    simp [Matrix.one_kronecker_one]
  | succ n H=>
    change colorV M u x.1*chain (colorV M u) (rowWord n x.2)=
      ∑y:F×Row n,(vertex u x.1 y.1*monoAt u n x.2 y.2)⊗ₖ(M y.1*chain M (rowWord n y.2))
    rw [H,Fintype.sum_prod_type]
    simp only [colorV,Matrix.mul_kronecker_mul,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
theorem row_observable (M:F→Color ι K) (u:K) (n:ℕ) (x:Row n):
    (chain (colorV M u) (rowWord n x)).trace=∑y:Row n,transfer u n x y*(chain M (rowWord n y)).trace:=by
  rw [row_contraction,Matrix.trace_sum]
  simp only [Matrix.trace_kronecker,transfer]
def crossing (M:F→Color ι K) (p:F):Strip ι K:=fun a b=>if b.1=p then M a.1 a.2 b.2 else 0
def idMark (M:F→Color ι K) (p:F):Strip ι K:=(1:Aux K)⊗ₖM p
def traceMark (M:F→Color ι K) (p:F):Strip ι K:=fun a b=>if a.1=p then M b.1 a.2 b.2 else 0
theorem colorV_deform (M:F→Color ι K) (u:K) (p:F):
    colorV M u p=(u*(u+2)) • idMark M p+(u+2) • crossing M p-u • traceMark M p:=by
  ext ⟨a,i⟩ ⟨b,j⟩
  simp only [colorV,Matrix.sum_apply,Matrix.kronecker_apply,vertex_formula,Matrix.add_apply,Matrix.sub_apply,
    Matrix.smul_apply,smul_eq_mul,idMark,crossing,traceMark,Matrix.one_apply,add_mul,sub_mul,
    Finset.sum_add_distrib,Finset.sum_sub_distrib,ite_and,ite_mul,zero_mul]
  by_cases H:a=b <;>by_cases E:p=b <;>by_cases D:a=p <;>
    simp [H,E,D,eq_comm,Finset.sum_ite_eq,Finset.sum_ite_eq'] <;>ring
def carrier (M:F→Color ι K) (A:Color ι K) (p:F):Strip ι K:=
  fun a b=>if b.1=p then (M a.1*A) a.2 b.2 else 0
theorem cross_carrier (M:F→Color ι K) (A:Color ι K) (p q:F):
    crossing M p*carrier M A q=carrier M (M p*A) q:=by
  ext ⟨a,i⟩ ⟨b,j⟩
  by_cases H:b=q
  · subst b;simp [crossing,carrier,Matrix.mul_apply,Fintype.sum_prod_type,ite_mul,Finset.sum_ite_eq]
  · simp [crossing,carrier,Matrix.mul_apply,Fintype.sum_prod_type,H]
theorem row_last (M:F→Color ι K) (s:Word) (p:F):chain (crossing M) (s++[p])=carrier M (chain M s) p:=by
  induction s with
  | nil =>ext a b;simp [chain,crossing,carrier]
  | cons q s H=>simp only [List.cons_append,chain,H,cross_carrier]
theorem carrier_trace (M:F→Color ι K) (A:Color ι K) (p:F):
    (carrier M A p).trace=(A*M p).trace:=by
  rw [Matrix.trace_mul_comm]
  simp [carrier,Matrix.trace,Matrix.diag_apply,Fintype.sum_prod_type]
theorem zero_trace (M:F→Color ι K) (s:Word) (H:s≠[]):(chain (crossing M) s).trace=(chain M s).trace:=by
  induction s using List.reverseRecOn with
  | nil=>exact (H rfl).elim
  | append_singleton s p _=>rw [row_last,carrier_trace,chain_append];simp [chain]
theorem move_idMark (M:F→Color ι K) (p q:F):crossing M p*idMark M q=crossing M q*crossing M p:=by
  ext ⟨a,i⟩ ⟨b,j⟩
  simp only [crossing,idMark,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.kronecker_apply,Matrix.one_apply,
    ite_mul,mul_ite,zero_mul,mul_zero,one_mul]
  by_cases H:p=b <;>simp [H,eq_comm,Finset.sum_ite_eq,Finset.sum_comm]
theorem trace_mark_read (M:F→Color ι K) (p q:F) (a b:F) (i j:ι):
    (crossing M p*traceMark M q) (a,i) (b,j)=if p=q then (M a*M b) i j else 0:=by
  simp only [crossing,traceMark,Matrix.mul_apply,Fintype.sum_prod_type,ite_mul,mul_ite,zero_mul,mul_zero]
  by_cases H:p=q
  · subst q;simp [Finset.sum_ite_eq]
  · simp [H,Ne.symm H,Finset.sum_ite_eq]
theorem double_cross_read (M:F→Color ι K) (p a b:F) (i j:ι):
    (crossing M p*crossing M p) (a,i) (b,j)=if b=p then (M a*M p) i j else 0:=by
  by_cases H:b=p
  · subst b;simp [crossing,Matrix.mul_apply,Fintype.sum_prod_type,ite_mul,Finset.sum_ite_eq]
  · simp [crossing,Matrix.mul_apply,Fintype.sum_prod_type,H]
theorem move_traceMark (M:F→Color ι K) (p q:F):
    crossing M p*traceMark M q=if p=q then ∑r:F,crossing M r*crossing M r else 0:=by
  ext ⟨a,i⟩ ⟨b,j⟩
  rw [trace_mark_read]
  by_cases H:p=q
  · simp only [H,if_true,Matrix.sum_apply,double_cross_read]
    simp
  · simp [H]
def derivativeMark (M:F→Color ι K) (p:F):Strip ι K:=
  (2:K) • idMark M p+crossing M p-traceMark M p
theorem marked_density (M:F→Color ι K) (p q:F):
    (3:K) • (crossing M p*crossing M q)-crossing M p*derivativeMark M q=
      (2:K) • (crossing M p*crossing M q)-(2:K) • (crossing M q*crossing M p)+
      (if p=q then ∑r:F,crossing M r*crossing M r else 0):=by
  unfold derivativeMark
  rw [Matrix.mul_sub,Matrix.mul_add,Matrix.mul_smul,move_idMark,move_traceMark]
  ext a b
  simp only [Matrix.smul_apply,Matrix.add_apply,Matrix.sub_apply,smul_eq_mul]
  ring
end AdS5CFT4.Perturbative.SO6R
#print axioms AdS5CFT4.Perturbative.SO6R.marked_density
