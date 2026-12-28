import AdS5CFT4.Localization.MatrixVectorField
/-! # Finite-N Hermitian matrix Schwinger–Dyson / loop equation
One background Stein identity and the polynomial Vandermonde derivative
generate the join/split recursion on every measured gauge-invariant trace
word of the zero-instanton sphere model. -/
open MeasureTheory MvPolynomial Finset Real
noncomputable section
namespace AdS5CFT4.Localization.MatrixLoop
open MatrixStein MatrixVectorField

theorem avg_sum {N ι} (s : Finset ι) (f : ι→Poly N) : avg (∑ i∈s,f i)=∑ i∈s,avg (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [avg]
  | insert a s ha ih => simp [ha,avg_add,ih]

theorem loop (N k : ℕ) (p : Poly N) : W (T N (k+1)*p)=
    W ((∑ l∈range k,T N l*T N (k-1-l))*p+V k p) := by
  let q := z N*p
  have E : z N*(T N (k+1)*p)=∑ i : Fin N,X i*((X i)^k*q) := by
    unfold T q;simp only [Finset.sum_mul,Finset.mul_sum]
    apply sum_congr rfl;intro i _;ring
  have D (i : Fin N) : pderiv i ((X i)^k*q)=(k : Poly N)*X i^(k-1)*q+X i^k*pderiv i q := by
    simp only [pderiv_mul,pderiv_pow,pderiv_X_self,mul_one]
  have S : (∑ i : Fin N,pderiv i ((X i)^k*q))=z N*((∑ l∈range k,T N l*T N (k-1-l))*p+V k p) := by
    simp_rw [D,sum_add_distrib,←Finset.sum_mul,←Finset.mul_sum]
    change (k : Poly N)*T N (k-1)*q+V k q=_
    rw [split_pairs];unfold q;rw [v_mul,v_z];ring
  unfold W
  rw [E,avg_sum]
  simp_rw [stein]
  rw [←avg_sum,S]
theorem v_T (N k m : ℕ) : V k (T N m)=(m : Poly N)*T N (k+(m-1)) := by
  unfold V T
  simp only [map_sum,pderiv_pow,Finset.mul_sum]
  apply sum_congr rfl;intro i _
  rw [sum_eq_single i]
  · simp only [pderiv_X_self,mul_one,pow_add];ring
  · intro j _ n;rw [pderiv_X_of_ne n];ring
  · simp
theorem T_zero (N : ℕ) : T N 0=C (N:ℝ) := by simp [T]

def word (N : ℕ) (ds : List ℕ) : Poly N := (ds.map (T N)).prod
def moment (N : ℕ) (ds : List ℕ) := W (word N ds)
@[simp] theorem word_nil (N : ℕ) : word N []=1 := rfl
@[simp] theorem word_cons (N d : ℕ) (ds : List ℕ) : word N (d::ds)=T N d*word N ds := rfl
theorem moment_perm (N : ℕ) {a b : List ℕ} (h : a.Perm b) : moment N a=moment N b := by
  rw [moment,moment,word,word,(h.map _).prod_eq]
theorem moment_nil (N : ℕ) : moment N []=1 := W_one _
theorem moment_zero (N : ℕ) (ds : List ℕ) : moment N (0::ds)=(N:ℝ)*moment N ds := by
  simp only [moment,word_cons,T_zero,W_Cmul]

/-- List of merge terms corresponding to choosing each marked trace once.
The prefix records earlier factors which are not differentiated. -/
def merges (k : ℕ) (pre : List ℕ) : List ℕ→List (ℕ×List ℕ)
  | [] => []
  | d::ls => (d,(k+(d-1))::(pre++ls)) :: merges k (d::pre) ls

theorem word_append (N : ℕ) (a b : List ℕ) : word N (a++b)=word N a*word N b := by simp [word]
theorem v_word (N k : ℕ) (pre ds : List ℕ) :
    word N pre*V k (word N ds)=
      ((merges k pre ds).map (fun t ↦(t.1 : Poly N)*word N t.2)).sum := by
  induction ds generalizing pre with
  | nil => simp [merges]
  | cons d ds ih =>
    simp only [word_cons,v_mul,v_T,merges,List.map_cons,List.sum_cons,word_append]
    rw [←ih,word_cons];ring

theorem W_merge (N : ℕ) (a : List (ℕ×List ℕ)) :
    W ((a.map (fun t ↦(t.1 : Poly N)*word N t.2)).sum)=
      (a.map (fun t ↦(t.1:ℝ)*moment N t.2)).sum := by
  induction a with
  | nil => simp [W,avg]
  | cons t a ih =>
    simp only [List.map_cons,List.sum_cons,W_add,ih,moment]
    rw [←map_natCast (C (R:=ℝ) (σ:=Fin N)) t.1,W_Cmul]

theorem word_loop (N k : ℕ) (ds : List ℕ) :
    moment N ((k+1)::ds) =
      (∑ l∈range k,moment N (l::(k-1-l)::ds))+
      ((merges k [] ds).map (fun t ↦(t.1:ℝ)*moment N t.2)).sum := by
  have H := v_word N k [] ds
  simp only [word_nil,one_mul] at H
  rw [moment,word_cons,loop,W_add,H,W_merge,Finset.sum_mul,W_sum]
  congr 1;apply sum_congr rfl;intro l _
  simp only [moment,word_cons,mul_assoc]
#print axioms loop
#print axioms word_loop
end AdS5CFT4.Localization.MatrixLoop
