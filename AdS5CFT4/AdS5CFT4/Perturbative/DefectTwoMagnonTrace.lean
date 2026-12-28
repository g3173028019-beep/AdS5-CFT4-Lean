import AdS5CFT4.Perturbative.DefectFunnelMPS
import AdS5CFT4.Perturbative.BetheTwoSpinNorm

/-! Actual finite-k D3–D5 two-magnon trace for the rotated scalar
polarization (vacuum t3, impurity t1). Source 1506.06958 Eq.4.8–4.11.
Expand the real finite fuzzy matrices before any geometric sum.
The polynomial form is nonsingular even for odd k with zero Cartan
eigenvalues, unlike intermediate ratio formulas. -/
noncomputable section
namespace AdS5CFT4.Perturbative.DefectTwoMagnon
open Matrix Finset
open AdS5CFT4.Localization.RankJumpNahm (M X Z E F t)
open scoped BigOperators
set_option backward.isDefEq.respectTransparency false

def edgeWeight(k:ℕ)(i j:Fin k):ℝ:=
  if j.val=i.val+1 then (j:ℝ)*((k:ℝ)-(j:ℝ))/4
  else if i.val=j.val+1 then (i:ℝ)*((k:ℝ)-(i:ℝ))/4 else 0

theorem x_entry(k:ℕ)(i j:Fin k):X k i j=
    (1/2:ℂ)*((if j.val=i.val+1 then (Real.sqrt ((j:ℝ)*((k:ℝ)-(j:ℝ))):ℂ) else 0)+
      if i.val=j.val+1 then (Real.sqrt ((i:ℝ)*((k:ℝ)-(i:ℝ))):ℂ) else 0):=by
  simp only [X,F,E,Matrix.transpose_apply,Matrix.smul_apply,Matrix.add_apply,Matrix.of_apply,smul_eq_mul]

theorem edge_exact(k:ℕ)(i j:Fin k):X k i j*X k j i=(edgeWeight k i j:ℂ):=by
  rw [x_entry,x_entry]
  unfold edgeWeight
  by_cases H:j.val=i.val+1
  · have N:¬i.val=j.val+1:=by omega
    simp only [if_pos H,if_neg N,add_zero,zero_add]
    have P:0≤(j:ℝ)*((k:ℝ)-(j:ℝ)):=mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (by exact_mod_cast j.isLt.le))
    have T:=congrArg (fun a:ℝ=>(a:ℂ)) (Real.sq_sqrt P)
    push_cast at T ⊢
    linear_combination (1/4:ℂ)*T
  · by_cases N:i.val=j.val+1
    · simp only [if_neg H,if_pos N,add_zero,zero_add]
      have P:0≤(i:ℝ)*((k:ℝ)-(i:ℝ)):=mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (by exact_mod_cast i.isLt.le))
      have T:=congrArg (fun a:ℝ=>(a:ℂ)) (Real.sq_sqrt P)
      push_cast at T ⊢
      linear_combination (1/4:ℂ)*T
    · simp [H,N]

def gapTrace(k r s:ℕ):ℂ:=((X k*Z k^r)*(X k*Z k^s)).trace

theorem cartan_powers(k r:ℕ):Z k^r=Matrix.diagonal (fun i=>(t k i:ℂ)^r):=by
  unfold Z
  rw [Matrix.diagonal_pow]
  congr 1

theorem actual_color_gap(k r s:ℕ):
    gapTrace k r s=∑i:Fin k,∑j:Fin k,(edgeWeight k i j:ℂ)*(t k j:ℂ)^r*(t k i:ℂ)^s:=by
  unfold gapTrace
  rw [cartan_powers,cartan_powers]
  unfold Matrix.trace Matrix.diag
  change (∑ i:Fin k, ∑ j:Fin k, (X k*diagonal (fun i=>(t k i:ℂ)^r)) i j * (X k*diagonal (fun i=>(t k i:ℂ)^s)) j i) = _
  simp only [Matrix.mul_diagonal]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [show X k i j*(t k j:ℂ)^r*(X k j i*(t k i:ℂ)^s)=
    (X k i j*X k j i)*(t k j:ℂ)^r*(t k i:ℂ)^s by ring,edge_exact]

theorem gap_reflect(k r s:ℕ):gapTrace k r s=gapTrace k s r:=by
  unfold gapTrace
  exact Matrix.trace_mul_comm _ _

theorem two_color_trace(r s:ℕ):
    gapTrace 2 r s=(1/4:ℂ)*((-(1/2:ℂ))^r*(1/2:ℂ)^s+(1/2:ℂ)^r*(-(1/2:ℂ))^s):=by
  rw [actual_color_gap]
  norm_num [Fin.sum_univ_two,edgeWeight,t]
  ring

#print axioms actual_color_gap
#print axioms two_color_trace
end AdS5CFT4.Perturbative.DefectTwoMagnon
