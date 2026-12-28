import AdS5CFT4.Perturbative.SO6TransferRTT
import Mathlib.Tactic
namespace AdS5CFT4.Moduli.CoulombSO6Boundary
open Matrix AdS5CFT4.Perturbative.SO6R
open scoped BigOperators
abbrev M := Aux ℂ
abbrev V := F → ℂ
def e (o : F) : V := fun i => if i=o then 1 else 0
def Q (n : V) : M := vecMulVec n n
def X (n : V) (o : F) : M := vecMulVec n (e o)
def Y (n : V) (o : F) : M := vecMulVec (e o) n
def S (b c : ℂ) (n : V) : M := c • 1 + (b-c) • Q n
def localV (u : ℂ) (n : V) (o : F) : M := ∑ q : F,n q • vertex u o q
def form (a b c : ℂ) (n : V) (o : F) : M := (a*n o) • 1 + b • X n o + c • Y n o
theorem actual_local (u : ℂ) (n : V) (o : F) :
    localV u n o = form (u*(u+2)) (u+2) (-u) n o := by
  ext i j
  simp only [localV,form,X,Y,e,Matrix.sum_apply,Matrix.smul_apply,Matrix.add_apply,
    smul_eq_mul,Matrix.one_apply,vecMulVec_apply,vertex_formula,mul_add,mul_sub,
    Finset.sum_add_distrib,Finset.sum_sub_distrib,ite_and,mul_ite,mul_zero,mul_one]
  by_cases h : i=j <;> by_cases h2 : o=j <;> by_cases h3 : i=o <;>
    simp [h,h2,h3,eq_comm] <;> ring
private theorem rankmul (u v w z : V) :
    vecMulVec u v * vecMulVec w z = (∑ i:F,v i*w i) • vecMulVec u z := by
  rw [vecMulVec_mul_vecMulVec,←vecMulVec_smul]
  rfl
private theorem unitcross (n : V) (o : F) : (∑ i:F,n i*e o i)=n o := by
  simp [e,mul_ite]
private theorem crossunit (n : V) (o : F) : (∑ i:F,e o i*n i)=n o := by
  simp [e,ite_mul]
theorem Qsq (n : V) (hn : ∑ i:F,n i*n i=1) : Q n*Q n=Q n := by
  simp [Q,rankmul,hn]
private theorem QX (n:V) (hn:∑ i:F,n i*n i=1) (o:F) : Q n*X n o=X n o := by
  simp [Q,X,rankmul,hn]
private theorem YQ (n:V) (hn:∑ i:F,n i*n i=1) (o:F) : Y n o*Q n=Y n o := by
  simp [Q,Y,rankmul,hn]
private theorem QY (n:V) (o:F) : Q n*Y n o=n o • Q n := by
  simp [Q,Y,rankmul,unitcross]
private theorem XQ (n:V) (o:F) : X n o*Q n=n o • Q n := by
  simp [Q,X,rankmul,crossunit]
theorem SSi (b c:ℂ) (hb:b≠0) (hc:c≠0) (n:V) (hn:∑ i:F,n i*n i=1) :
    S b c n * S b⁻¹ c⁻¹ n = 1 := by
  unfold S
  simp only [add_mul,mul_add,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one,Qsq n hn,smul_smul]
  have hc1 : c⁻¹*c=1 := inv_mul_cancel₀ hc
  have H : c⁻¹*(b-c)+((b⁻¹-c⁻¹)*c+(b⁻¹-c⁻¹)*(b-c))=0 := by
    field_simp [hb,hc] <;> ring
  rw [hc1,one_smul,add_assoc,←add_smul,←add_smul,H,zero_smul,add_zero]
theorem local_intertwine (u:ℂ) (n:V) (hn:∑ i:F,n i*n i=1) (o:F) :
    S (u+2) (-u) n * (localV u n o)ᵀ = localV u n o * S (u+2) (-u) n := by
  rw [actual_local]
  have xt : (X n o)ᵀ=Y n o := transpose_vecMulVec _ _
  have yt : (Y n o)ᵀ=X n o := transpose_vecMulVec _ _
  unfold S form
  simp only [transpose_add,transpose_smul,transpose_one,xt,yt,add_mul,mul_add,
    Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one,QX n hn,YQ n hn,QY,XQ,smul_smul]
  module

def bnd (n:V) : (L:ℕ) → Row L → ℂ
 | 0,_=>1
 | L+1,y=>n y.1*bnd n L y.2
def revMono (u:ℂ) : (L:ℕ) → Row L → Row L → M
 | 0,_,_=>1
 | L+1,x,y=>revMono u L x.2 y.2*vertex u x.1 y.1
def revTransfer (u:ℂ) (L:ℕ) : Matrix (Row L) (Row L) ℂ := fun x y=>(revMono u L x y).trace
def fwd (u:ℂ) (n:V) : (L:ℕ) → Row L → M
 | 0,_=>1
 | L+1,x=>localV u n x.1*fwd u n L x.2
def rev (u:ℂ) (n:V) : (L:ℕ) → Row L → M
 | 0,_=>1
 | L+1,x=>rev u n L x.2*localV u n x.1
theorem actual_transport (u:ℂ) (n:V) (hn:∑ i:F,n i*n i=1) (L:ℕ) (x:Row L) :
    S (u+2) (-u) n * (fwd u n L x)ᵀ = rev u n L x * S (u+2) (-u) n := by
  induction L with
  | zero =>simp [fwd,rev]
  | succ L ih =>rw [fwd,rev,transpose_mul,←Matrix.mul_assoc,ih,Matrix.mul_assoc,local_intertwine u n hn,←Matrix.mul_assoc]
theorem actual_reversal_trace (u:ℂ) (h0:u≠0) (h2:u+2≠0) (n:V)
    (hn:∑ i:F,n i*n i=1) (L:ℕ) (x:Row L) : (fwd u n L x).trace=(rev u n L x).trace := by
  have hs:=SSi (u+2) (-u) h2 (neg_ne_zero.mpr h0) n hn
  have hsi : S (u+2)⁻¹ (-u)⁻¹ n * S (u+2) (-u) n = 1 := by
    simpa only [inv_inv] using SSi (u+2)⁻¹ (-u)⁻¹ (inv_ne_zero h2) (inv_ne_zero (neg_ne_zero.mpr h0)) n hn
  calc
    _ = ((fwd u n L x)ᵀ).trace := (trace_transpose _).symm
    _ = ((S (u+2)⁻¹ (-u)⁻¹ n * S (u+2) (-u) n)*(fwd u n L x)ᵀ).trace := by rw [hsi,Matrix.one_mul]
    _ = ((S (u+2) (-u) n*(fwd u n L x)ᵀ)*S (u+2)⁻¹ (-u)⁻¹ n).trace := by
      rw [Matrix.mul_assoc,trace_mul_comm (S (u+2)⁻¹ (-u)⁻¹ n) (S (u+2) (-u) n * (fwd u n L x)ᵀ)]
    _ = _ := by rw [actual_transport u n hn,Matrix.mul_assoc,hs,Matrix.mul_one]
theorem weighted_fwd (u:ℂ) (n:V) (L:ℕ) (x:Row L) :
    (∑ y:Row L,bnd n L y • monoAt u L x y)=fwd u n L x := by
  induction L with
  | zero =>change (∑ y:Unit,(1:ℂ) • (1:M))=1;simp
  | succ L ih =>
    change (∑ y:F×Row L,_) = _
    rw [Fintype.sum_prod_type,fwd,localV,Finset.sum_mul,←ih]
    simp only [bnd,monoAt,Finset.mul_sum,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
    apply Finset.sum_congr rfl;intro q _
    apply Finset.sum_congr rfl;intro y _
    try rw [mul_comm (bnd n L y)]
theorem weighted_rev (u:ℂ) (n:V) (L:ℕ) (x:Row L) :
    (∑ y:Row L,bnd n L y • revMono u L x y)=rev u n L x := by
  induction L with
  | zero =>change (∑ y:Unit,(1:ℂ) • (1:M))=1;simp
  | succ L ih =>
    change (∑ y:F×Row L,_) = _
    rw [Fintype.sum_prod_type,rev,localV,←ih,Finset.sum_mul]
    simp only [bnd,revMono,Finset.mul_sum,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
    rw [Finset.sum_comm]
theorem actual_transfer_parity (u:ℂ) (h0:u≠0) (h2:u+2≠0) (n:V)
    (hn:∑ i:F,n i*n i=1) (L:ℕ) (x:Row L) :
    (∑ y:Row L,bnd n L y*transfer u L x y) = ∑ y:Row L,bnd n L y*revTransfer u L x y := by
  simpa only [←weighted_fwd,←weighted_rev,trace_sum,trace_smul,smul_eq_mul,transfer,revTransfer] using actual_reversal_trace u h0 h2 n hn L x

def diagWord {N:ℕ} (rho:Fin N→ℂ) (n:Fin N→V) : (L:ℕ)→Row L→Matrix (Fin N) (Fin N) ℂ
 | 0,_=>1
 | L+1,y=>diagonal (fun i=>rho i*n i y.1)*diagWord rho n L y.2
theorem diagWord_actual {N:ℕ} (rho:Fin N→ℂ) (n:Fin N→V) (L:ℕ) (y:Row L) :
    diagWord rho n L y=diagonal (fun i=>rho i^L*bnd (n i) L y) := by
  induction L with
  | zero =>simp [diagWord,bnd,diagonal_one]
  | succ L ih =>rw [diagWord,ih,diagonal_mul_diagonal];congr 1;funext i;simp [bnd,pow_succ,Pi.mul_apply];ring
theorem actual_color_trace {N:ℕ} (rho:Fin N→ℂ) (n:Fin N→V) (L:ℕ) (y:Row L) :
    (diagWord rho n L y).trace=∑ i:Fin N,rho i^L*bnd (n i) L y := by rw [diagWord_actual,trace_diagonal]
theorem actual_finite_color_transfer {N:ℕ} (rho:Fin N→ℂ) (n:Fin N→V)
    (hn:∀ i,∑ j:F,n i j*n i j=1) (u:ℂ) (h0:u≠0) (h2:u+2≠0) (L:ℕ) (x:Row L) :
    (∑ y:Row L,(diagWord rho n L y).trace*transfer u L x y)=
      ∑ y:Row L,(diagWord rho n L y).trace*revTransfer u L x y := by
  simp_rw [actual_color_trace,Finset.sum_mul]
  calc
    _ = ∑ i:Fin N,∑ y:Row L,rho i^L*bnd (n i) L y*transfer u L x y := Finset.sum_comm
    _ = ∑ i:Fin N,∑ y:Row L,rho i^L*bnd (n i) L y*revTransfer u L x y := by
      simp_rw [mul_assoc,←Finset.mul_sum,actual_transfer_parity u h0 h2 _ (hn _) L x]
    _ = _ := Finset.sum_comm

#print axioms actual_local
#print axioms actual_reversal_trace
#print axioms actual_finite_color_transfer
end AdS5CFT4.Moduli.CoulombSO6Boundary
