import AdS5CFT4.Perturbative.SMTModeShift

/-! Exact finite-cutoff near-BPS normal-order contact.
No infinite-mode summability assumption is needed on a
fixed finite cutoff. The remaining mode number h(n) is
literally Σ_{1≤l≤n}1/l, and the trace-mode subtraction
retains the decoupled center instead of imposing U(N)=SU(N). -/
noncomputable section
namespace AdS5CFT4.Perturbative.SMT
open Matrix Finset MvPolynomial
open scoped Kronecker

variable {α:Type*}[Fintype α][DecidableEq α]

theorem lift1_on_X(A:Matrix α α ℂ)(j:α):
    lift1 A (X j)=∑i:α,C (A i j)*X i:=by
  unfold lift1
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ h;rw [pderiv_X_of_ne (Ne.symm h),mul_zero]
  · simp

theorem lift1_from_columns(A:Matrix α α ℂ)(p:P α):
    lift1 A p=∑j:α,lift1 A (X j)*pderiv j p:=by
  simp_rw [lift1_on_X,Finset.sum_mul]
  unfold lift1
  rw [Finset.sum_comm]

theorem scaled_lift(c:ℂ)(A:Matrix α α ℂ)(p:P α):
    lift1 (c • A) p=C c*lift1 A p:=by
  simp only [lift1,Matrix.smul_apply,smul_eq_mul,map_mul,Finset.mul_sum,mul_assoc]

def harmonicContact(n:ℕ):ℂ:=∑l∈Finset.range (n+1),(l:ℂ)⁻¹

def weightedMode(K:ℕ):Matrix (Fin (K+1)) (Fin (K+1)) ℂ:=
  ∑l∈Finset.range (K+1),(l:ℂ)⁻¹ • modeProject K l

theorem weighted_mode_entry(K:ℕ)(u v:Fin (K+1)):
    weightedMode K u v=if u=v then harmonicContact u.val else 0:=by
  unfold weightedMode
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,modeProject]
  by_cases h:u=v
  · subst v
    rw [if_pos rfl]
    simp only [true_and,mul_ite,mul_one,mul_zero]
    unfold harmonicContact
    have E:(∑l∈Finset.range (u.val+1),if l≤u.val then (l:ℂ)⁻¹ else 0)=
        ∑l∈Finset.range (K+1),if l≤u.val then (l:ℂ)⁻¹ else 0:=by
      apply Finset.sum_subset (Finset.range_mono (by omega))
      intro l _ H
      simp only [Finset.mem_range] at H
      simp [show ¬l≤u.val by omega]
    rw [←E]
    apply Finset.sum_congr rfl
    intro l hl
    simp [show l≤u.val by simpa [Finset.mem_range] using hl]
  · simp [h]

variable {ι:Type*}[Fintype ι][DecidableEq ι]

def physicalInteraction(K:ℕ)(p:P (ModeColor K ι)):P (ModeColor K ι):=
  ∑l∈Finset.range (K+1),C ((l:ℂ)⁻¹)*interactionBlock K l p

def physicalNormal(K:ℕ)(p:P (ModeColor K ι)):P (ModeColor K ι):=
  ∑l∈Finset.range (K+1),C ((l:ℂ)⁻¹)*normalBlock K l p

theorem harmonic_normal_operator(K:ℕ)(p:P (ModeColor K ι)):
    physicalInteraction K p=physicalNormal K p+
      lift1 (weightedMode K ⊗ₖ colorCasimir (ι:=ι)) p:=by
  unfold physicalInteraction physicalNormal
  simp_rw [true_normal_block,mul_add,Finset.sum_add_distrib]
  congr 1
  simp_rw [←scaled_lift,←lift1_sum]
  congr 1
  ext r s
  simp only [Matrix.sum_apply]
  change (∑l∈Finset.range (K+1),(l:ℂ)⁻¹*(modeProject K l r.1 s.1*colorCasimir (ι:=ι) r.2 s.2))=
    weightedMode K r.1 s.1*colorCasimir (ι:=ι) r.2 s.2
  simp [weightedMode,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Finset.sum_mul,mul_assoc]

def traceCreation(K:ℕ)(n:Fin (K+1)):P (ModeColor K ι):=
  ∑i:ι,X (n,i,i)
def traceAnnihilate(K:ℕ)(n:Fin (K+1))(p:P (ModeColor K ι)):P (ModeColor K ι):=
  ∑j:ι,pderiv (n,j,j) p
def numberMode(K:ℕ)(n:Fin (K+1))(p:P (ModeColor K ι)):P (ModeColor K ι):=
  ∑i:ι,∑j:ι,X (n,i,j)*pderiv (n,i,j) p

theorem self_energy_color(K:ℕ)(n:Fin (K+1))(i j:ι):
    (∑a:ι,∑b:ι,C (colorCasimir (ι:=ι) (a,b) (i,j))*X (n,a,b))=
      C (2:ℂ)*(C (Fintype.card ι:ℂ)*X (n,i,j)-
        (if i=j then traceCreation (ι:=ι) K n else 0)):=by
  have E(a b:ι):C (colorCasimir (ι:=ι) (a,b) (i,j))*X (n,a,b)=
      C (2:ℂ)*(C (Fintype.card ι:ℂ)*C (delta a i)*C (delta b j)*X (n,a,b)-
        C (delta i j)*C (delta a b)*X (n,a,b)):=by
    simp [colorCasimir,map_mul,map_sub]
    ring
  simp_rw [E,←Finset.mul_sum,Finset.sum_sub_distrib]
  congr 1
  congr 1
  · simp [delta,ite_mul,mul_ite,Finset.sum_ite_eq,Finset.sum_ite_eq',mul_assoc]
  · by_cases h:i=j <;>
    simp [delta,h,ite_mul,mul_ite,Finset.sum_ite_eq,Finset.sum_ite_eq',traceCreation]

theorem self_energy_column(K:ℕ)(n:Fin (K+1))(i j:ι):
    lift1 (weightedMode K ⊗ₖ colorCasimir (ι:=ι)) (X (n,i,j))=
      C (2*harmonicContact n.val)*
      (C (Fintype.card ι:ℂ)*X (n,i,j)-
        (if i=j then traceCreation (ι:=ι) K n else 0)):=by
  rw [lift1_on_X,Fintype.sum_prod_type]
  have E(m:Fin (K+1)):
      (∑ab:ι×ι,C ((weightedMode K ⊗ₖ colorCasimir (ι:=ι)) (m,ab) (n,(i,j)))*X (m,ab))=
        if m=n then C (harmonicContact n.val)*(∑a:ι,∑b:ι,
          C (colorCasimir (ι:=ι) (a,b) (i,j))*X (n,a,b)) else 0:=by
    by_cases h:m=n
    · subst m
      simp [Matrix.kronecker_apply,weighted_mode_entry,Fintype.sum_prod_type,map_mul,mul_assoc,Finset.mul_sum]
    · simp [Matrix.kronecker_apply,weighted_mode_entry,h]
  simp_rw [E]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true,self_energy_color,map_mul]
  ring

theorem actual_harmonic_self_energy(K:ℕ)(p:P (ModeColor K ι)):
    lift1 (weightedMode K ⊗ₖ colorCasimir (ι:=ι)) p=
      ∑n:Fin (K+1),C (2*harmonicContact n.val)*
        (C (Fintype.card ι:ℂ)*numberMode K n p-
          traceCreation K n*traceAnnihilate K n p):=by
  rw [lift1_from_columns]
  simp only [Fintype.sum_prod_type,self_energy_column,numberMode,traceCreation,traceAnnihilate]
  apply Finset.sum_congr rfl
  intro n _
  simp only [mul_assoc,sub_mul,Finset.sum_sub_distrib,←Finset.mul_sum]
  congr 1
  congr 1
  simp [ite_mul,zero_mul,Finset.sum_ite_eq,Finset.sum_ite_eq',Finset.mul_sum]

#print axioms weighted_mode_entry
#print axioms harmonic_normal_operator
#print axioms self_energy_column
#print axioms actual_harmonic_self_energy
end AdS5CFT4.Perturbative.SMT
