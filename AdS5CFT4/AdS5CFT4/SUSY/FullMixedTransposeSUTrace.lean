import AdS5CFT4.SUSY.FullMixedTransposeTraceThree
import AdS5CFT4.SUSY.FullMixedSU
/-! Physical trace-free SU projection of the actual mixed
three-trace charge conjugation readout. Projection is applied
to the genuine normalized creators before forming the word. -/
noncomputable section
namespace AdS5CFT4.SUSY.FullMixed
open Matrix Finset
open SL2Finite (Ix Mat PE E d E_trans)
open scoped Classical

lemma modeLinear_transpose {N : ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W]
    (f : Ix N→W) (M : Mat N ℂ) :
    modeLinear (fun r => f (d r)) M=modeLinear f M.transpose := by
  change (∑ r : Ix N, M r.1 r.2 • f (d r))=∑ r : Ix N,M r.2 r.1 • f r
  exact Equiv.sum_comp (Equiv.prodComm (Fin N) (Fin N))
    (fun r : Ix N=>M r.2 r.1 • f r)

lemma PE_transpose (N : ℕ) (α : ℂ) (r : Ix N) :
    (PE α r : Mat N ℂ).transpose = PE α (d r) := by
  unfold PE
  rw [Matrix.transpose_sub,E_trans,Matrix.transpose_smul,Matrix.transpose_one,
    ←E_trans,Matrix.trace_transpose]

def suCreator {K L N : ℕ} (c : Label K L) (r : Ix N) : Op K L N :=
    projectedMode (1/(N:ℂ)) (Cmat c) r

lemma actual_ct_suCreator {K L N : ℕ} (c : Label K L) (r : Ix N) :
    colorTranspose*suCreator c r=suCreator c (d r)*colorTranspose := by
  unfold suCreator
  rw [←project_right]
  have H : (fun x : Ix N=>colorTranspose*Cmat c x)=
      (fun x : Ix N=>Cmat c (d x)*colorTranspose) := by
    funext x
    exact ct_create (c,x)
  rw [H,project_left]
  change modeLinear (fun x : Ix N=>Cmat c (d x)) (PE (1/(N:ℂ)) r)*colorTranspose=_
  rw [modeLinear_transpose,PE_transpose]
  rfl

private lemma linear_exchange {A I J : Type*} [Ring A] [Algebra ℂ A] [Fintype I] [Fintype J]
    (a : I→A) (b : J→A) (c : I→ℂ) (d : J→ℂ) (z : ℂ)
    (h : ∀ i j,a i*b j=z • (b j*a i)) :
    (∑ i,c i • a i)*(∑ j,d j • b j)=z • ((∑ j,d j • b j)*(∑ i,c i • a i)) := by
  simp only [sum_mul,mul_sum,smul_mul_assoc,mul_smul_comm,smul_smul,smul_sum,h]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  congr 1
  ring

lemma suCreator_exchange {K L N : ℕ} (a b : Label K L) (p q : Ix N) :
    suCreator a p*suCreator b q=koszul a b • (suCreator b q*suCreator a p) := by
  unfold suCreator projectedMode modeLinear
  exact linear_exchange (A:=Op K L N)
    (fun i : Ix N=>create (a,i)) (fun j : Ix N=>create (b,j))
    (fun i=>PE (1/(N:ℂ)) p i.1 i.2) (fun j=>PE (1/(N:ℂ)) q j.1 j.2)
    (koszul a b) (fun i j=>creation_exchange (a,i) (b,j))

lemma ct_su_eval {K L N : ℕ} (a : Label K L) (p : Ix N) (v : Mix K L N) :
    colorTranspose (suCreator a p v)=suCreator a (d p) (colorTranspose v) :=
  congrArg (fun M : Op K L N=>M v) (actual_ct_suCreator a p)

lemma su_exchange_eval {K L N : ℕ} (a b : Label K L) (p q : Ix N) (v : Mix K L N) :
    suCreator a p (suCreator b q v)=koszul a b • suCreator b q (suCreator a p v) :=
  congrArg (fun M : Op K L N=>M v) (suCreator_exchange a b p q)

lemma su_reverse_three {K L N : ℕ} (a b c : Label K L) (p q r : Ix N) (v : Mix K L N) :
    suCreator a p (suCreator b q (suCreator c r v))=
      reverseSign a b c • suCreator c r (suCreator b q (suCreator a p v)) := by
  rw [su_exchange_eval a b,su_exchange_eval a c,map_smul,smul_smul,su_exchange_eval b c,smul_smul]
  rfl

def suTraceThree {K L N : ℕ} (a b c : Label K L) : Mix K L N :=
  ∑ i : Fin N,∑ j : Fin N,∑ k : Fin N,
    suCreator a (i,j) (suCreator b (j,k) (suCreator c (k,i) (vacuum K L N)))

theorem ct_su_trace_three {K L N : ℕ} (a b c : Label K L) :
    colorTranspose (suTraceThree (N:=N) a b c)=reverseSign a b c • suTraceThree c b a := by
  unfold suTraceThree
  simp only [map_sum,ct_su_eval,ct_vacuum,smul_sum,d]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro k _
  exact su_reverse_three a b c (k,i) (j,k) (i,j) (vacuum K L N)

theorem actual_C_su_trace_three {K L N : ℕ} (a b c : Label K L) :
    chargeConj 3 (suTraceThree (N:=N) a b c)=
      (-reverseSign a b c) • suTraceThree c b a := by
  simp only [chargeConj,LinearMap.smul_apply,ct_su_trace_three,smul_smul]
  norm_num

#print axioms actual_ct_suCreator
#print axioms suCreator_exchange
#print axioms actual_C_su_trace_three
end AdS5CFT4.SUSY.FullMixed
