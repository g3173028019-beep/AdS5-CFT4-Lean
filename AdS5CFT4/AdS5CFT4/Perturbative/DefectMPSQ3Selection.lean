import AdS5CFT4.Perturbative.DefectMPSQ3Global

/-! Physical one-point linear functional on all finite
spin configurations. Its color coefficient is the
actual trace MPS. Each real exchange is symmetric for
the bilinear pairing; the physical third-charge
commutator is skew, so nonzero Q3 eigenvalue
forces zero one-point coefficient. -/
noncomputable section
namespace AdS5CFT4.Perturbative.DefectMPS
open Matrix Equiv Equiv.Perm Finset XYBilocal
open scoped BigOperators
variable {n:ℕ}

def pair(u v:State n):ℂ:=∑ f:Config n,u f*v f

def configSwap(i j:Fin n):Config n≃Config n where
  toFun f:=f∘Equiv.swap i j
  invFun f:=f∘Equiv.swap i j
  left_inv f:=by funext x;simp
  right_inv f:=by funext x;simp

theorem actual_P_pair(i j:Fin n)(u v:State n):
    pair (P i j u) v=pair u (P i j v):=by
  unfold pair
  have H:=Equiv.sum_comp (configSwap i j) (fun f=>u f*v (f∘Equiv.swap i j))
  change (∑ f:Config n,u (f∘Equiv.swap i j)*v ((f∘Equiv.swap i j)∘Equiv.swap i j))=
    ∑ f:Config n,u f*v (f∘Equiv.swap i j) at H
  have E(f:Config n):(f∘Equiv.swap i j)∘Equiv.swap i j=f:=by funext x;simp
  change (∑ f:Config n,u (f∘Equiv.swap i j)*v f)=∑ f:Config n,u f*v (f∘Equiv.swap i j)
  simpa only [E] using H

theorem pair_sub_left(u v w:State n):pair (u-v) w=pair u w-pair v w:=by
  simp [pair,sub_mul,sum_sub_distrib]
theorem pair_sub_right(u v w:State n):pair u (v-w)=pair u v-pair u w:=by
  simp [pair,mul_sub,sum_sub_distrib]
theorem pair_sum_left{ι:Type*}(s:Finset ι)(u:ι→State n)(v:State n):
    pair (∑ i∈s,u i) v=∑ i∈s,pair (u i) v:=by
  unfold pair
  simp_rw [Finset.sum_apply,sum_mul]
  rw [sum_comm]
theorem pair_sum_right{ι:Type*}(s:Finset ι)(u:State n)(v:ι→State n):
    pair u (∑ i∈s,v i)=∑ i∈s,pair u (v i):=by
  unfold pair
  simp_rw [Finset.sum_apply,mul_sum]
  rw [sum_comm]

theorem local_skew(a b c:Fin (n+3))(u v:State (n+3)):
    pair (local3 a b c u) v= -pair u (local3 a b c v):=by
  change pair (P b c (P a b u)-P a b (P b c u)) v=
    -pair u (P b c (P a b v)-P a b (P b c v))
  simp only [pair_sub_left,pair_sub_right,actual_P_pair]
  ring

theorem physical_Q3_skew(u v:State (n+3)):
    pair (physicalQ3 n u) v= -pair u (physicalQ3 n v):=by
  unfold physicalQ3
  simp only [LinearMap.sum_apply,pair_sum_left,pair_sum_right,local_skew,sum_neg_distrib]

def onePoint(k n:ℕ)(u:State (n+3)):ℂ:=pair (mpsState k n) u

theorem actual_nonzero_Q3_selection(k n:ℕ)(u:State (n+3))(q:ℂ)(Q:q≠0)
    (E:physicalQ3 n u=q•u):onePoint k n u=0:=by
  have H:=physical_Q3_skew (mpsState k n) u
  rw [actual_Q3_annihilation,E] at H
  change pair 0 u= -pair (mpsState k n) (q•u) at H
  have A:pair (mpsState k n) (q•u)=q*pair (mpsState k n) u:=by
    unfold pair
    simp only [Pi.smul_apply,smul_eq_mul]
    simp_rw [show ∀f:Config (n+3),mpsState k n f*(q*u f)=q*(mpsState k n f*u f) by intro f;ring]
    rw [mul_sum]
  rw [A] at H
  have Z:pair (0:State (n+3)) u=0:=by simp [pair]
  rw [Z] at H
  have A0:q*pair (mpsState k n) u=0:=by linear_combination -H.symm
  exact (mul_eq_zero.mp A0).resolve_left Q

#print axioms physical_Q3_skew
#print axioms actual_nonzero_Q3_selection
end AdS5CFT4.Perturbative.DefectMPS
