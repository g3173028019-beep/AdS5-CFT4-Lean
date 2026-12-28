import AdS5CFT4.Localization.DGWBorelTaylorExtract
import AdS5CFT4.Localization.MassKernel
/-! Genuine sum of the complete perturbative Borel transform over
all positive Matsubara modes. The Taylor expansion is exchanged only
inside its true absolutely convergent disk. -/
noncomputable section
open Real Filter Finset
open scoped Topology
namespace AdS5CFT4.Localization.DGWBorelAllOrder
open DGWRankPolynomial MassKernel

def fullBorel(n:ℕ)(t:ℝ):ℝ:=∑'j,B n (t/(p j)^2)/p j
def bmode(n j k:ℕ)(t:ℝ):ℝ:=TaylorCoeff n (k+1)*t^(k+1)/(p j)^(2*(k+1)+1)
def leroyCoeff(n k:ℕ):ℝ:=TaylorCoeff n (k+1)*moment (2*(k+1)+1)

theorem b_zero {n:ℕ}(N:2≤n):TaylorCoeff n 0=0:=by
  rw [←extract_eq N];exact Q_at_zero N

attribute [local irreducible] TaylorCoeff

theorem mode_series {n:ℕ}(N:2≤n)(j:ℕ){t:ℝ}(T:|t|<1):
    HasSum (fun k↦bmode n j k t) (B n (t/(p j)^2)/p j):=by
  have P:1≤p j:=by unfold p;linarith [Nat.cast_nonneg (α:=ℝ) j]
  have U:|t/(p j)^2|<1:=by
    rw [abs_div,abs_pow,abs_of_nonneg (p_pos j).le]
    exact (div_lt_one (by positivity)).2 (T.trans_le (one_le_pow₀ P))
  have H:=actual_B_series N U
  have G:HasSum (fun k↦TaylorCoeff n (k+1)*(t/(p j)^2)^(k+1)) (B n (t/(p j)^2)):=by
    have A:=H.summable.sum_add_tsum_nat_add 1
    rw [H.tsum_eq] at A
    simp only [sum_range_one,b_zero N,zero_mul,zero_add] at A
    have S:=((summable_nat_add_iff 1).2 H.summable).hasSum
    convert S using 1
    exact A.symm
  convert G.div_const (p j) using 1
  funext k
  unfold bmode
  rw [div_pow,←pow_mul,pow_succ (p j) (2*(k+1))]
  ring

theorem mode_absolute {n:ℕ}(N:2≤n){t:ℝ}(T:|t|<1):
    Summable (fun x:ℕ×ℕ↦|bmode n x.1 x.2 t|):=by
  let a(k:ℕ):ℝ:=|TaylorCoeff n (k+1)*t^(k+1)|
  have A:Summable a:=by
    have H:=((summable_nat_add_iff 1).2 (actual_B_series N T).summable).norm
    simpa [a,Real.norm_eq_abs] using H
  let b(j:ℕ):ℝ:=1/(p j)^3
  have P(x:ℕ×ℕ):0≤a x.2*b x.1:=mul_nonneg (abs_nonneg _) (div_nonneg zero_le_one (pow_nonneg (p_pos _).le _))
  have M:Summable (fun x:ℕ×ℕ↦a x.2*b x.1):=by
    apply (summable_prod_of_nonneg P).2
    refine ⟨fun j↦A.mul_right _,?_⟩
    simp_rw [tsum_mul_right]
    exact (sum_moment (by decide:1<3)).mul_left (∑'k,a k)
  apply M.of_nonneg_of_le (fun _↦abs_nonneg _) (fun x↦?_ )
  unfold bmode a b
  rw [abs_div,abs_of_nonneg (by have:=p_pos x.1;positivity),←div_eq_mul_one_div]
  apply div_le_div_of_nonneg_left (abs_nonneg _) (by have:=p_pos x.1;positivity)
  exact pow_le_pow_right₀ (by unfold p;linarith [Nat.cast_nonneg (α:=ℝ) x.1]) (by omega)

theorem bmode_row(n k:ℕ)(t:ℝ):
    (∑'j,bmode n j k t)=leroyCoeff n k*t^(k+1):=by
  unfold bmode leroyCoeff moment
  have E(j:ℕ):TaylorCoeff n (k+1)*t^(k+1)/(p j)^(2*(k+1)+1)=
    (TaylorCoeff n (k+1)*t^(k+1))*(1/(p j)^(2*(k+1)+1)):=by ring
  simp_rw [E,tsum_mul_left]
  ring

theorem full_B_series {n:ℕ}(N:2≤n){t:ℝ}(T:|t|<1):
    HasSum (fun k↦leroyCoeff n k*t^(k+1)) (fullBorel n t):=by
  have A:Summable (fun x:ℕ×ℕ↦bmode n x.1 x.2 t):=
    .of_norm (by simpa only [Real.norm_eq_abs] using mode_absolute N T)
  have B:Summable (fun x:ℕ×ℕ↦bmode n x.2 x.1 t):=A.prod_symm
  have C:Summable (fun k↦∑'j,bmode n j k t):=B.prod
  have D:(∑' x:ℕ×ℕ,bmode n x.1 x.2 t)=fullBorel n t:=by
    rw [A.tsum_prod]
    simp_rw [(mode_series N _ T).tsum_eq,fullBorel]
  have E:(∑'k,leroyCoeff n k*t^(k+1))=fullBorel n t:=by
    calc
      _=∑'k,∑'j,bmode n j k t:=by simp_rw [bmode_row]
      _=∑'x:ℕ×ℕ,bmode n x.2 x.1 t:=B.tsum_prod.symm
      _=∑'x:ℕ×ℕ,bmode n x.1 x.2 t:=by
        simpa only [Equiv.prodComm_apply,Prod.fst_swap,Prod.snd_swap] using (Equiv.prodComm ℕ ℕ).tsum_eq (fun x:ℕ×ℕ↦bmode n x.1 x.2 t)
      _=_:=D
  have S:Summable (fun k↦leroyCoeff n k*t^(k+1)):=by simpa only [bmode_row] using C
  exact E ▸ S.hasSum

#print axioms mode_absolute
#print axioms full_B_series
end AdS5CFT4.Localization.DGWBorelAllOrder
