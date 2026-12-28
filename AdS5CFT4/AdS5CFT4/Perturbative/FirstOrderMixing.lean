import AdS5CFT4.Perturbative.BMNTraceSpectrum

/-! # A finite eigenspace perturbation with the actual correction to the vector

In a known complete simple basis of the leading operator, a left eigenfunctional
that is nonzero on the selected vector determines the unique linear energy
correction. We construct the correction vector, normalized to have no component
along the starting eigenvector, and retain the exact quadratic residual. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BMN.TwoLoop
open Module Finset
open scoped BigOperators
set_option linter.unusedSimpArgs false
variable {ι V : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup V] [Module ℂ V]

theorem coordinate_action (b : Basis ι ℂ V) (H : V→ₗ[ℂ]V) (e : ι→ℂ)
    (diag : ∀j,H (b j)=e j • b j) (v : V) (j : ι) :
    b.equivFun (H v) j=e j*b.equivFun v j :=by
  conv_lhs => rw [←b.sum_equivFun v]
  simp only [map_sum,map_smul,diag,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Basis.equivFun_self,smul_smul,
    mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  ring

theorem left_projects (b : Basis ι ℂ V) (i : ι) (l : V→ₗ[ℂ]ℂ) (off : ∀j,j≠i→l (b j)=0) (v : V) :
    l v=b.equivFun v i*l (b i) :=by
  conv_lhs =>rw [←b.sum_equivFun v]
  simp only [map_sum,map_smul,smul_eq_mul]
  apply Finset.sum_eq_single i
  · intro j _ neq;rw [off j neq,mul_zero]
  · simp

theorem eigen_residual (H W : V→ₗ[ℂ]V) (u v : V) (e μ g : ℂ)
    (base : H u=e • u) (mix : W u+H v=μ • u +e • v) :
    H (u+g • v)+g • W (u+g • v)-(e+g*μ) • (u+g • v)=g^2 • (W v-μ • v) :=by
  have E : W u=μ • u+e • v-H v:=by rw [←mix];abel
  simp only [map_add,map_smul,base,E,smul_add,add_smul,smul_sub,smul_smul]
  module

theorem build_correction (b : Basis ι ℂ V) (H W : V→ₗ[ℂ]V) (e : ι→ℂ) (i : ι)
    (diag : ∀j,H (b j)=e j • b j) (simple : Function.Injective e) (l : V→ₗ[ℂ]ℂ)
    (notNull : l (b i)≠0) (off : ∀j,j≠i→l (b j)=0) :
    let μ:=l (W (b i))/l (b i)
    ∃v,b.equivFun v i=0 ∧ W (b i)+H v=μ • b i+e i • v ∧
      ∀g : ℂ, H (b i+g • v)+g • W (b i+g • v)-(e i+g*μ) • (b i+g • v)=g^2 • (W v-μ • v) :=by
  let μ:=l (W (b i))/l (b i)
  let c:=b.equivFun (W (b i))
  have ci : c i=μ:=by dsimp [c,μ];rw [left_projects b i l off, mul_div_cancel_right₀ _ notNull];rfl
  let w : ι→ℂ:=fun j=>if j=i then 0 else c j/(e i-e j)
  let v:=b.equivFun.symm w
  have vc : b.equivFun v=w:=b.equivFun.apply_symm_apply w
  have eq : W (b i)+H v=μ • b i+e i • v :=by
    apply b.equivFun.injective;funext j
    simp only [map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,coordinate_action b H e diag]
    change c j+e j*b.equivFun v j=_
    rw [vc,b.equivFun_self]
    by_cases h : j=i
    · subst j;simp [w,ci]
    · simp [w,h,Ne.symm h];field_simp [sub_ne_zero.mpr (fun z=>h (simple z).symm)];ring
  refine ⟨v,by rw [vc];simp [w],eq,?_⟩
  exact fun g=>eigen_residual H W (b i) v (e i) μ g (diag i) eq

end AdS5CFT4.Perturbative.BMN.TwoLoop
#print axioms AdS5CFT4.Perturbative.BMN.TwoLoop.build_correction
