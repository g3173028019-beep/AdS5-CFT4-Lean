import AdS5CFT4.Perturbative.MagnonBoundDirichlet

/-! # Actual bottom of the one-loop Bloch-fiber Dirichlet form

Every ℓ²-relative wave has finite hopping energy since the cluster has
uniformly bounded degree. The local exact identity can therefore be
summed over the entire infinite configuration space, without an
implicit convergence or compact-support premise. -/
noncomputable section
namespace AdS5CFT4.Perturbative.MagnonRep.Cluster
open Complex Real
open scoped BigOperators
set_option linter.unusedSimpArgs false

def origin {n} (r : Fin n→ℕ) : Conf n:=⟨0,r⟩
def size {n} (f : Conf n→ℂ) :=∑'r : Fin n→ℕ,normSq (f (origin r))
def form {n} (f : Conf n→ℂ) :=∑'r : Fin n→ℕ,cell f (origin r)
def Hilbert {n} (f : Conf n→ℂ) :=Summable fun r : Fin n→ℕ=>normSq (f (origin r))

theorem push_summable {n} {z : ℂ} {f : Conf n→ℂ} (B : Bloch z f) (H : Hilbert f) (j : ℕ) :
    Summable fun r : Fin n→ℕ=>normSq (f (push j (origin r))):=by
  unfold Hilbert at H
  cases j with
  | zero=>
    apply (H.mul_left (normSq z)).congr
    intro r;change normSq z*normSq (f (origin r))=normSq (f (shift (origin r) 1));rw [B _,map_mul]
  | succ j=>by_cases J : j<n
            · let i : Fin n:=⟨j,J⟩
              let t : (Fin n→ℕ)→Fin n→ℕ:=fun r k=>r k+if k=i then 1 else 0
              have T : Function.Injective t:=by
                intro r s L;funext k;exact Nat.add_right_cancel (congrFun L k)
              simp only [push,dif_pos J]
              change Summable ((fun r : Fin n→ℕ=>normSq (f (origin r))) ∘ t)
              exact (show Summable (fun r : Fin n→ℕ=>normSq (f (origin r))) from H).comp_injective T
            · simpa only [push,dif_neg J] using H

theorem diff_bound (a b : ℂ) : normSq (a-b)≤2*(normSq a+normSq b):=by
  simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im]
  nlinarith [sq_nonneg (a.re+b.re),sq_nonneg (a.im+b.im)]

theorem cell_summable {n} {z : ℂ} {f : Conf n→ℂ} (B : Bloch z f) (H : Hilbert f) :
    Summable fun r : Fin n→ℕ=>cell f (origin r):=by
  apply summable_sum;intro i _
  exact Summable.of_nonneg_of_le (fun _=>normSq_nonneg _) (fun _=>diff_bound _ _)
    (((push_summable B H i.val).add (push_summable B H (i.val+1))).mul_left 2)

theorem ground_bound {n} {z : ℂ} {f : Conf n→ℂ} (B : Bloch z f) (H : Hilbert f) :
    band ((n:ℝ)+1) z*size f≤form f:=by
  unfold size form
  rw [←H.tsum_mul_left]
  exact (H.mul_left _).tsum_le_tsum (fun _=>cell_bound B _) (cell_summable B H)

theorem bound_attains {p : ℝ} (P : 0<p) (Q : p<2*Real.pi) (n : ℕ) :
    let f:=psi (n:=n) (phase p)
    Hilbert f ∧ 0<size f ∧ form f=band ((n:ℝ)+1) (phase p)*size f:=by
  have Z : phase p≠0:=Complex.exp_ne_zero _
  have H : Hilbert (psi (n:=n) (phase p)) :=(normalizable P Q n 0).summable
  refine ⟨H,?_,?_⟩
  · have E : 1≤size (psi (n:=n) (phase p)):=by
      simpa only [size,origin,nonzero_wave,map_one] using H.le_tsum (fun _ : Fin n=>0) (fun _ _=>normSq_nonneg _)
    linarith
  · simp only [form,sharp_cell Z,size,H.tsum_mul_left]

theorem equality_cells {n} {z : ℂ} {f : Conf n→ℂ} (B : Bloch z f) (H : Hilbert f)
    (E : form f=band ((n:ℝ)+1) z*size f) (r : Fin n→ℕ) (k : Fin (n+1)) :
    diff f (origin r) k=mean z f (origin r):=by
  let d : (Fin n→ℕ)→ℝ:=fun r=>cell f (origin r)-band ((n:ℝ)+1) z*normSq (f (origin r))
  have D : Summable d:=(cell_summable B H).sub (H.mul_left _)
  have P : ∀r,0≤d r:=fun r=>sub_nonneg.2 (cell_bound B _)
  have T : ∑'r,d r=0:=by
    rw [show (∑'r,d r)=form f-band ((n:ℝ)+1) z*size f by
      unfold d form size;rw [(cell_summable B H).tsum_sub (H.mul_left _),H.tsum_mul_left],E,sub_self]
  have R:=D.le_tsum r (fun s _=>P s)
  rw [T] at R
  have I:=cell_square B (origin r)
  have L : ∑i : Fin (n+1),normSq (diff f (origin r) i-mean z f (origin r))=0:=by dsimp [d] at R;linarith [P r]
  have K:=Finset.single_le_sum (f:=fun i : Fin (n+1)=>normSq (diff f (origin r) i-mean z f (origin r)))
    (fun i _=>normSq_nonneg _) (Finset.mem_univ k)
  rw [L] at K
  exact sub_eq_zero.mp (Complex.normSq_eq_zero.mp (le_antisymm K (normSq_nonneg _)))

end AdS5CFT4.Perturbative.MagnonRep.Cluster
#print axioms AdS5CFT4.Perturbative.MagnonRep.Cluster.ground_bound
#print axioms AdS5CFT4.Perturbative.MagnonRep.Cluster.equality_cells
