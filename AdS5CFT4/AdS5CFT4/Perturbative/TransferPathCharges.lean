import AdS5CFT4.Perturbative.TransferCharges

/-! # Spin-path readout of higher transfer charges on arbitrary color words

Selecting k identity vertices in the monodromy contributes exactly to [uᵏ]T(u).
At a marked site the physical bit remains in place; at an ordinary site it is
swapped with the running auxiliary bit. Closing the auxiliary bit is the actual
trace, including both closures if every site is marked. -/
noncomputable section
namespace AdS5CFT4.Perturbative.XXX
open Matrix Polynomial
open scoped BigOperators
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
variable {K ι : Type*} [CommRing K] [Fintype ι] [DecidableEq ι]

def allJets (M : Bool→Mat ι K) : Word→ℕ→Strip ι K
  | [],0=>1
  | [],_+1=>0
  | p::w,0=>crossing M p*allJets M w 0
  | p::w,k+1=>crossing M p*allJets M w (k+1)+marked M p*allJets M w k

theorem c_vertex (M : Bool→Mat ι K) (p : Bool) :
    colorV (CL M) Polynomial.X p =
      (crossing M p).map Polynomial.C + (Polynomial.X : Polynomial K) • (marked M p).map Polynomial.C := by
  rw [colorV_deform]
  congr 1
  · apply Matrix.ext;intro a b
    simp [CL,crossing,apply_ite Polynomial.C]
  · congr 1
    apply Matrix.ext;intro a b
    simp [CL,marked,Matrix.kronecker_apply,Matrix.one_apply,apply_ite Polynomial.C]

theorem Xcoeff (A : Strip ι (Polynomial K)) (k : ℕ) :
    coefficient ((Polynomial.X : Polynomial K) • A) (k+1) = coefficient A k := by
  apply Matrix.ext;intro i j
  simp [coefficient,Matrix.smul_apply,Polynomial.coeff_X_mul]
theorem Xconstant (A : Strip ι (Polynomial K)) :
    coefficient ((Polynomial.X : Polynomial K) • A) 0=0 := by
  apply Matrix.ext;intro i j
  simp [coefficient,Matrix.smul_apply]

theorem coeff_add_matrix (A B : Strip ι (Polynomial K)) (k : ℕ) :
    coefficient (A+B) k = coefficient A k+coefficient B k := by
  ext i j;simp [coefficient,Matrix.add_apply]

theorem allJets_coefficient (M : Bool→Mat ι K) (w : Word) (k : ℕ) :
    coefficient (chain (colorV (CL M) Polynomial.X) w) k=allJets M w k := by
  induction w generalizing k with
  | nil =>
    cases k <;> ext i j <;> by_cases h : i=j <;>
      simp [allJets,coefficient,chain,Matrix.one_apply,h,Polynomial.coeff_one]
  | cons p w ih =>
    rw [chain,c_vertex,Matrix.add_mul,Matrix.smul_mul,coeff_add_matrix,coeff_const_mul]
    cases k <;> simp [Xconstant,Xcoeff,coeff_const_mul,ih,allJets]

def appendBit (f : Bool) (path : Bool×Word) : Bool×Word := (path.1,f::path.2)
def paths : Word→ℕ→Bool→List (Bool×Word)
  | [],0,a=>[(a,[])]
  | [],_+1,_=>[]
  | p::w,0,a=>(paths w 0 p).map (appendBit a)
  | p::w,k+1,a=>(paths w (k+1) p).map (appendBit a) ++ (paths w k a).map (appendBit p)

def restrictEnd (b : Bool) (L : List (Bool×Word)) : List Word :=
  L.filterMap fun r=>if r.1=b then some r.2 else none
def closed (w : Word) (k : ℕ) : List Word :=
  restrictEnd false (paths w k false)++restrictEnd true (paths w k true)

def lettersAt (M : Bool→Mat ι K) (b : Bool) (L : List (Bool×Word)) : Mat ι K :=
  ((restrictEnd b L).map (chain M)).sum

theorem append_read (M : Bool→Mat ι K) (b p : Bool) (L : List (Bool×Word)) :
    lettersAt M b (L.map (appendBit p))=M p*lettersAt M b L := by
  induction L with
  | nil => simp [lettersAt,restrictEnd]
  | cons r L ih =>
    by_cases h : r.1=b <;>
      simp [lettersAt,restrictEnd,appendBit,h,chain,mul_add] at ih ⊢ <;> exact ih

def stripBlock (A : Strip ι K) (a b : Bool) : Mat ι K := fun i j=>A (a,i) (b,j)

theorem open_cross (M : Bool→Mat ι K) (p a b : Bool) (A : Strip ι K) :
    stripBlock (crossing M p*A) a b=M a*stripBlock A p b := by
  ext i j
  cases p <;> simp [stripBlock,crossing,Matrix.mul_apply,Fintype.sum_prod_type,Fintype.sum_bool]

theorem open_mark (M : Bool→Mat ι K) (p a b : Bool) (A : Strip ι K) :
    stripBlock (marked M p*A) a b=M p*stripBlock A a b := by
  ext i j
  cases a <;> simp [stripBlock,marked,Matrix.mul_apply,Matrix.kronecker_apply,Matrix.one_apply,
    Fintype.sum_prod_type,Fintype.sum_bool]

theorem open_paths (M : Bool→Mat ι K) (w : Word) (k : ℕ) (a b : Bool) :
    stripBlock (allJets M w k) a b = lettersAt M b (paths w k a) := by
  induction w generalizing k a b with
  | nil =>
    cases k <;> ext i j <;> cases a <;> cases b <;>
      simp [stripBlock,allJets,lettersAt,restrictEnd,paths,chain,Matrix.one_apply]
  | cons p w ih =>
    cases k with
    | zero=>simp [allJets,paths,open_cross,ih,append_read]
    | succ k =>
      have add (A B : Strip ι K) : stripBlock (A+B) a b=stripBlock A a b+stripBlock B a b := rfl
      have append (L T : List (Bool×Word)) : lettersAt M b (L++T)=lettersAt M b L+lettersAt M b T := by
        simp [lettersAt,restrictEnd,List.sum_append]
      simp [allJets,paths,add,open_cross,open_mark,ih,append,append_read]

theorem closed_paths (M : Bool→Mat ι K) (w : Word) (k : ℕ) :
    (allJets M w k).trace=((closed w k).map fun v=>(chain M v).trace).sum := by
  have tr (A : Strip ι K) : A.trace=(stripBlock A false false).trace+(stripBlock A true true).trace := by
    simp [Matrix.trace,Matrix.diag_apply,stripBlock,Fintype.sum_prod_type,Fintype.sum_bool,add_comm]
  rw [tr,open_paths,open_paths]
  simp [lettersAt,closed,List.sum_append,Matrix.trace_list_sum,Function.comp_def]

/-- A finite integral word certificate for an arbitrary coefficient of the true
periodic transfer matrix, at arbitrary length and color rank. -/
theorem charge_readout (M : Bool→Mat ι K) (n k : ℕ) (x : Row n) :
    (∑ y : Row n,charge K n k x y * (chain M (rowWord n y)).trace) =
    ((closed (rowWord n x) k).map fun v=>(chain M v).trace).sum := by
  have r:=congrArg (fun p : Polynomial K=>p.coeff k) (row_observable (CL M) Polynomial.X n x)
  have ht (A : Strip ι (Polynomial K)) : A.trace.coeff k=(coefficient A k).trace := by
    simp [Matrix.trace,Matrix.diag_apply,coefficient,Polynomial.finsetSum_coeff]
  rw [ht,allJets_coefficient,closed_paths] at r
  simp only [Polynomial.finsetSum_coeff,constant_color_word,←AddMonoidHom.map_trace,Polynomial.coeff_mul_C] at r
  exact r.symm

end AdS5CFT4.Perturbative.XXX
#print axioms AdS5CFT4.Perturbative.XXX.charge_readout
